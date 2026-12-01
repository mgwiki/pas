<?php
declare(strict_types=1);

const PROOF_PREVIEW_BYTES = 64000;

function theoremPresentation(string $root, string $source): ?array
{
    $pas = getenv('PFA_PAS_BIN') ?: dirname(__DIR__) . '/pas';
    if (!is_executable($pas)) {
        error_log('PFA Explorer: cannot execute pas for theorem presentation.');
        return null;
    }

    $file = tmpfile();
    if ($file === false) {
        return null;
    }

    try {
        $size = strlen($source);
        if (fwrite($file, $source) !== $size || !fflush($file)) {
            return null;
        }
        // Invoke the parser directly. The document source never becomes a shell argument.
        $process = proc_open(
            [$pas, '-theorem', $root, stream_get_meta_data($file)['uri']],
            [0 => ['file', '/dev/null', 'r'], 1 => ['pipe', 'w'], 2 => ['file', '/dev/null', 'w']],
            $pipes
        );
        if (!is_resource($process)) {
            return null;
        }

        $output = stream_get_contents($pipes[1]);
        fclose($pipes[1]);
        if (proc_close($process) !== 0 || $output === false) {
            return null;
        }
        $parts = explode("\n", $output, 4);
        if (count($parts) !== 4 || $parts[1] === '' ||
            preg_match('/\A(\d+) (\d+) (\d+)\z/', $parts[0], $positions) !== 1) {
            return null;
        }
        [, $offset, $start, $length] = array_map('intval', $positions);
        if ($offset >= $size || $start > $size || $length > $size - $start) {
            return null;
        }

        return [
            'name' => $parts[1],
            'statement' => rtrim($parts[2], "\r"),
            'line' => $offset === 0 ? 1 : 1 + substr_count($source, "\n", 0, $offset),
            'proof' => $length === 0 ? null : trim(substr($source, $start, min($length, PROOF_PREVIEW_BYTES))),
            'truncated' => $length > PROOF_PREVIEW_BYTES,
        ];
    } finally {
        fclose($file);
    }
}
