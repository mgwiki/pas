<?php
declare(strict_types=1);

require dirname(__DIR__) . '/database.php';
require dirname(__DIR__) . '/theorem.php';

const PAGE_SIZE = 30;
const SOURCE_PREVIEW = 16000;

function param(string $name, string $default = ''): string
{
    return is_string($_GET[$name] ?? null) ? $_GET[$name] : $default;
}

function h(string $text): string
{
    return htmlspecialchars($text, ENT_QUOTES | ENT_SUBSTITUTE, 'UTF-8');
}

function url(string $view, array $parameters = []): string
{
    return '?' . http_build_query(['view' => $view] + $parameters, '', '&', PHP_QUERY_RFC3986);
}

function hashId(string $value): bool
{
    return preg_match('/\A[0-9a-f]{64}\z/i', $value) === 1;
}

function shortHash(string $id): string
{
    return substr($id, 0, 12) . '…' . substr($id, -6);
}

function documentTable(array $documents): void
{
    if (!$documents) {
        echo '<p class="empty">No documents found.</p>';
        return;
    }
    ?>
    <div class="table-wrap">
      <table>
        <thead><tr><th scope="col">File</th><th scope="col">Document SHA-256</th></tr></thead>
        <tbody>
        <?php foreach ($documents as $document): ?>
          <tr>
            <td><a href="<?= h(url('document', ['id' => $document['pfadocid']])) ?>"><?= h($document['name']) ?></a></td>
            <td><code title="<?= h($document['pfadocid']) ?>"><?= h(shortHash($document['pfadocid'])) ?></code></td>
          </tr>
        <?php endforeach; ?>
        </tbody>
      </table>
    </div>
    <?php
}

function theoremTable(array $theorems, bool $showDocument = true): void
{
    if (!$theorems) {
        echo '<p class="empty">No theorem records found.</p>';
        return;
    }
    ?>
    <div class="table-wrap">
      <table>
        <thead><tr>
          <th scope="col">Known ID</th><th scope="col">Term root</th>
          <?php if ($showDocument): ?><th scope="col">First recorded in</th><?php endif; ?>
        </tr></thead>
        <tbody>
        <?php foreach ($theorems as $theorem): ?>
          <tr>
            <td><a href="<?= h(url('theorem', ['id' => $theorem['knownid']])) ?>"><code title="<?= h($theorem['knownid']) ?>"><?= h(shortHash($theorem['knownid'])) ?></code></a></td>
            <td><code title="<?= h($theorem['tmroot']) ?>"><?= h(shortHash($theorem['tmroot'])) ?></code></td>
            <?php if ($showDocument): ?>
              <td><a href="<?= h(url('document', ['id' => $theorem['initpfadoc']])) ?>"><?= h($theorem['name'] ?? shortHash($theorem['initpfadoc'])) ?></a></td>
            <?php endif; ?>
          </tr>
        <?php endforeach; ?>
        </tbody>
      </table>
    </div>
    <?php
}

function pagination(string $view, array $parameters, int $page, bool $more): void
{
    if ($page === 1 && !$more) {
        return;
    }
    $section = $view === 'document' ? '#theorems' : '';
    ?>
    <nav class="pagination" aria-label="Pagination">
      <?php if ($page > 1): ?>
        <a class="button secondary" href="<?= h(url($view, $parameters + ['page' => $page - 1]) . $section) ?>">Previous</a>
      <?php endif; ?>
      <span>Page <?= $page ?></span>
      <?php if ($more): ?>
        <a class="button secondary" href="<?= h(url($view, $parameters + ['page' => $page + 1]) . $section) ?>">Next</a>
      <?php endif; ?>
    </nav>
    <?php
}

$view = param('view', 'documents');
$id = strtolower(param('id'));
$query = trim(param('q'));
$page = filter_var(param('page', '1'), FILTER_VALIDATE_INT, ['options' => ['min_range' => 1, 'max_range' => intdiv(PHP_INT_MAX, PAGE_SIZE)]]);
$offset = $page === false ? 0 : ($page - 1) * PAGE_SIZE;
// LIMIT and OFFSET are generated from bounded integers.
$limit = ' LIMIT ' . (PAGE_SIZE + 1) . ' OFFSET ' . $offset;
$documents = [];
$theorems = [];
$error = '';
$title = '';

try {
    if (!in_array($view, ['documents', 'theorems', 'document', 'theorem', 'source', 'search'], true)) {
        throw new DomainException('This page could not be found.', 404);
    }
    if (in_array($view, ['document', 'theorem', 'source'], true) && !hashId($id)) {
        throw new DomainException('Enter a complete 64-character hexadecimal ID.', 400);
    }
    if ($page === false || ($view === 'search' && (strlen($query) > 1024 || preg_match('//u', $query) !== 1))) {
        throw new DomainException('The page number or search term is invalid.', 400);
    }

    $db = connectDatabase();
    $theoremSelect = 'SELECT k.knownid, k.tmroot, k.initpfadoc, d.name
                      FROM known k LEFT JOIN pfadoc d ON d.pfadocid = k.initpfadoc';
    switch ($view) {
    case 'documents':
        $title = 'Documents';
        $documents = rows($db, 'SELECT pfadocid, name FROM pfadoc ORDER BY pfadocid' . $limit);
        break;
    case 'theorems':
        $title = 'Theorems';
        $theorems = rows($db, $theoremSelect . ' ORDER BY k.knownid' . $limit);
        break;
    case 'search':
        $title = 'Search results';
        if (hashId($query)) {
            $hash = strtolower($query);
            $documents = rows($db, 'SELECT pfadocid, name FROM pfadoc WHERE pfadocid = ?', [$hash]);
            $theorems = rows($db, $theoremSelect . ' WHERE k.knownid = ? OR k.tmroot = ? ORDER BY k.knownid' . $limit, [$hash, $hash]);
        } elseif ($query !== '') {
            $documents = rows($db, 'SELECT pfadocid, name FROM pfadoc WHERE LOCATE(?, name) > 0 ORDER BY pfadocid' . $limit, [$query]);
        }
        break;
    case 'document':
        $document = rows($db, 'SELECT name, SUBSTRING(contents, 1, ' . (SOURCE_PREVIEW + 1) . ') AS preview
                               FROM pfadoc WHERE pfadocid = ?', [$id])[0] ?? null;
        if ($document === null) {
            throw new DomainException('This document could not be found.', 404);
        }
        $title = $document['name'];
        $theorems = rows($db, 'SELECT knownid, tmroot FROM known WHERE initpfadoc = ? ORDER BY knownid' . $limit, [$id]);
        break;
    case 'theorem':
        $theorem = rows($db, 'SELECT k.knownid, k.tmroot, k.initpfadoc, d.name, d.contents
                             FROM known k LEFT JOIN pfadoc d ON d.pfadocid = k.initpfadoc
                             WHERE k.knownid = ?', [$id])[0] ?? null;
        if ($theorem === null) {
            throw new DomainException('This theorem could not be found.', 404);
        }
        $presentation = $theorem['contents'] === null
            ? null
            : theoremPresentation($theorem['tmroot'], $theorem['contents']);
        unset($theorem['contents']);
        $title = $presentation['name'] ?? 'Theorem';
        break;
    case 'source':
        $statement = $db->prepare('SELECT contents FROM pfadoc WHERE pfadocid = ?');
        $statement->execute([$id]);
        $source = $statement->fetchColumn();
        if ($source === false) {
            throw new DomainException('This document could not be found.', 404);
        }
        header('Content-Type: text/plain; charset=UTF-8');
        header('Content-Disposition: attachment; filename="' . $id . '.pfg"');
        header('X-Content-Type-Options: nosniff');
        echo $source;
        exit;
    }
} catch (DomainException $exception) {
    http_response_code($exception->getCode());
    $error = $exception->getMessage();
} catch (RuntimeException $exception) {
    error_log('PFA Explorer database error: ' . $exception->getMessage());
    http_response_code(503);
    $error = 'The proof database is unavailable.';
}

$more = count($documents) > PAGE_SIZE || count($theorems) > PAGE_SIZE;
$documents = array_slice($documents, 0, PAGE_SIZE);
$theorems = array_slice($theorems, 0, PAGE_SIZE);
$section = match ($view) {
    'documents', 'document', 'source' => 'documents',
    'theorems', 'theorem' => 'theorems',
    default => '',
};
header('Content-Type: text/html; charset=UTF-8');
header('X-Content-Type-Options: nosniff');
?>
<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title><?= h($error ? 'Explorer' : $title) ?> · Proof Assembly</title>
  <link rel="stylesheet" href="style.css">
</head>
<body>
  <header class="masthead">
    <div class="shell masthead-inner">
      <a class="brand" href="<?= h(url('documents')) ?>"><span aria-hidden="true">⊢</span> Proof Assembly</a>
      <nav aria-label="Explorer">
        <a href="<?= h(url('documents')) ?>" <?= $section === 'documents' ? 'aria-current="true"' : '' ?>>Documents</a>
        <a href="<?= h(url('theorems')) ?>" <?= $section === 'theorems' ? 'aria-current="true"' : '' ?>>Theorems</a>
      </nav>
    </div>
  </header>
  <main class="shell">
    <form class="search" method="get" role="search">
      <input type="hidden" name="view" value="search">
      <label for="q">Search the proof library</label>
      <div>
        <input id="q" name="q" type="search" maxlength="256" placeholder="Filename, document hash, known ID, or term root" value="<?= h($query) ?>" required>
        <button class="button" type="submit">Search</button>
      </div>
    </form>
    <?php if ($error !== ''): ?>
      <h1><?= h($error) ?></h1>
    <?php else: ?>
      <h1><?= h($title) ?></h1>
      <?php if ($view === 'documents'): ?>
        <p class="intro">Proof files checked and imported by <code>pas</code>.</p>
        <?php documentTable($documents); pagination($view, [], $page, $more); ?>
      <?php elseif ($view === 'theorems'): ?>
        <p class="intro">Known propositions and the files where they were first recorded.</p>
        <?php theoremTable($theorems); pagination($view, [], $page, $more); ?>
      <?php elseif ($view === 'search'): ?>
        <?php if ($query === ''): ?>
          <p>Enter a filename or hash.</p>
        <?php elseif (!$documents && !$theorems): ?>
          <p class="empty">No matches for “<?= h($query) ?>”.</p>
        <?php else: ?>
          <p class="intro">Matches for “<?= h($query) ?>”</p>
          <?php if ($documents): ?><h2>Documents</h2><?php documentTable($documents); endif; ?>
          <?php if ($theorems): ?><h2>Theorems</h2><?php theoremTable($theorems); endif; ?>
        <?php endif; ?>
        <?php pagination($view, ['q' => $query], $page, $more); ?>
      <?php elseif ($view === 'document'): ?>
        <dl class="facts"><dt>Document SHA-256</dt><dd><code><?= h($id) ?></code></dd></dl>
        <section>
          <div class="section-head">
            <h2>Proof source</h2>
            <a class="button secondary" href="<?= h(url('source', ['id' => $id])) ?>">Download .pfg</a>
          </div>
          <?php
          preg_match('/\A.{0,' . SOURCE_PREVIEW . '}/su', $document['preview'], $previewMatch);
          $preview = $previewMatch[0] ?? '';
          if ($preview !== $document['preview']): ?>
            <p class="intro">Preview of the first <?= number_format(SOURCE_PREVIEW) ?> characters.</p>
          <?php endif; ?>
          <pre tabindex="0" aria-label="Proof source"><code><?= h($preview) ?></code></pre>
        </section>
        <section id="theorems">
          <h2>Theorems first recorded here</h2>
          <?php theoremTable($theorems, false); pagination($view, ['id' => $id], $page, $more); ?>
        </section>
      <?php elseif ($view === 'theorem'): ?>
        <?php if ($presentation !== null): ?>
          <section aria-labelledby="statement">
            <h2 id="statement">Statement</h2>
            <p class="statement"><code><?= h($presentation['statement']) ?></code></p>
          </section>
          <?php if ($presentation['proof'] !== null): ?>
            <details class="proof">
              <summary>Proof source</summary>
              <pre tabindex="0" aria-label="Proof source"><code><?= h($presentation['proof']) ?></code></pre>
              <?php if ($presentation['truncated']): ?>
                <p><a href="<?= h(url('source', ['id' => $theorem['initpfadoc']])) ?>">Download the complete proof file</a></p>
              <?php endif; ?>
            </details>
          <?php else: ?>
            <p class="intro">The source declares this proposition as <code>Known</code>.</p>
          <?php endif; ?>
        <?php else: ?>
          <p class="intro">The statement could not be recovered from the source document.</p>
        <?php endif; ?>
        <dl class="facts">
          <dt>Known ID</dt><dd><code><?= h($theorem['knownid']) ?></code></dd>
          <dt>Term root</dt><dd><code><?= h($theorem['tmroot']) ?></code></dd>
          <dt>First recorded in</dt>
          <dd>
            <a href="<?= h(url('document', ['id' => $theorem['initpfadoc']])) ?>"><?= h($theorem['name'] ?? $theorem['initpfadoc']) ?></a>
            <?php if ($presentation !== null): ?>
              <span class="source-line">line <?= $presentation['line'] ?></span>
            <?php endif; ?>
          </dd>
        </dl>
      <?php endif; ?>
    <?php endif; ?>
  </main>
</body>
</html>
