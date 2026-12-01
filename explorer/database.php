<?php
declare(strict_types=1);

function connectDatabase(): PDO
{
    $user = getenv('PFA_DB_USER');
    if ($user === false || $user === '') {
        throw new RuntimeException('Set PFA_DB_USER to the explorer account.');
    }

    return new PDO(
        getenv('PFA_DB_DSN') ?: 'mysql:host=localhost;dbname=pfa;charset=utf8mb4',
        $user,
        getenv('PFA_DB_PASSWORD') ?: '',
        [
            PDO::ATTR_ERRMODE => PDO::ERRMODE_EXCEPTION,
            PDO::ATTR_DEFAULT_FETCH_MODE => PDO::FETCH_ASSOC,
            PDO::ATTR_EMULATE_PREPARES => false,
        ]
    );
}

function rows(PDO $db, string $sql, array $parameters = []): array
{
    $statement = $db->prepare($sql);
    $statement->execute($parameters);
    return $statement->fetchAll();
}
