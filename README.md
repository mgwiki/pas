# Proof Assembly

Proof Assembly checks formal proofs written in **pfa**. Its command-line checker, **`pas`**, reads HOTG documents in UTF-8 `.pfg` files. It checks each document against the built-in HOTG theory and imports verified files and their theorems into a MySQL database.

## Build

Use GNU Make, an OCaml native compiler, Zarith, and a C compiler. The build was tested with OCaml 5.3.

```sh
make
./pas --help
```

## Check a proof

Text mode uses the MySQL-compatible client at `/usr/bin/mysql` and connects to the `pfa` database as `pfa_bot`. Configure the connection in your MySQL client option file, or set `PAS_MYSQL_DEFAULTS_FILE` to an explicit option file containing a `[client]` section.

The database uses `pfadoc(pfadocid, name, contents)` and `known(knownid, tmroot, initpfadoc)`. Each file is imported in one transaction, keyed by its SHA-256 digest. Theorem references can resolve against the built-in axioms, earlier documents, or the database. Keep files that share object definitions in dependency order in the same invocation.

The repository includes a HOTG archive and several SMT examples. Load the archive first to supply the example's dependencies.

```sh
./pas -pfg examples/hotgdocsMay2022.pfg examples/smt_ind.pfg
```

For each completed file, `pas` prints its document count, the running total, and elapsed time. With the two larger proof files available locally, run them in this order so the second can look up theorems imported from the first.

```sh
./pas -pfg 100thms_12b.pfg
./pas -pfg 1777388823.pfg
```

Each command should report `Docs: 1 (1)`.

## Other modes

| Command | Behavior |
| --- | --- |
| `./pas -pfgdebug FILE.pfg ...` | Check and import text files with proof-checker diagnostics, including item positions on applicable failures. |
| `./pas -marshal FILE.pfg ...` | Check and import text files, then write a `.bin` file beside each input. |
| `./pas FILE.pfg.bin ...` | Check compatible binary documents using the built-in theory. Supply trusted files generated with the same build and include their dependencies in order. This mode works without MySQL. |

Set `PAS_TIMING=1` in text mode to see time spent in proof checking, MySQL lookups, and import.

## Database setup

For a fresh local database, an administrator can use the schema below. Give the `pfa_bot` account `SELECT`, `INSERT`, and `UPDATE` privileges on these tables. Use a server and client packet limit large enough for the longest file's hex-encoded contents.

```sql
CREATE DATABASE pfa CHARACTER SET utf8mb4;
USE pfa;

CREATE TABLE pfadoc (
  pfadocid CHAR(64) CHARACTER SET ascii COLLATE ascii_bin PRIMARY KEY,
  name TEXT NOT NULL,
  contents LONGTEXT NOT NULL
) ENGINE=InnoDB;

CREATE TABLE known (
  knownid CHAR(64) CHARACTER SET ascii COLLATE ascii_bin PRIMARY KEY,
  tmroot CHAR(64) CHARACTER SET ascii COLLATE ascii_bin NOT NULL,
  initpfadoc CHAR(64) CHARACTER SET ascii COLLATE ascii_bin NOT NULL,
  FOREIGN KEY (initpfadoc) REFERENCES pfadoc (pfadocid)
) ENGINE=InnoDB;
```

## Web explorer

The PHP explorer lists imported documents and known theorems, searches by
filename or full hash, and links theorem records to their originating proof
files. The theorem view shows the declaration name, a formatted statement,
and the original proof text when the originating file contains a proof. The
document view previews the stored source and offers the complete `.pfg` as a
download.

Build `pas` before starting the explorer. The explorer uses it to find the
statement by term root in the stored source, so existing imports work as-is.
Set `PFA_PAS_BIN` if the executable is installed outside the repository root.

Use PHP 8.0 or later with the `pdo_mysql` extension. Create a separate database
account and grant it read access to the two explorer tables.

```sql
GRANT SELECT ON pfa.pfadoc TO 'pfa_explorer'@'localhost';
GRANT SELECT ON pfa.known TO 'pfa_explorer'@'localhost';
```

Set `PFA_DB_USER` and supply `PFA_DB_PASSWORD` through the server environment.
The default DSN is `mysql:host=localhost;dbname=pfa;charset=utf8mb4`. Set
`PFA_DB_DSN` to override it, for example to use a custom Unix socket.

```sh
PFA_DB_USER=pfa_explorer php -S 127.0.0.1:8080 -t explorer/public
```

Open [the local explorer](http://127.0.0.1:8080/). For a web server running PHP,
set its document root to `explorer/public` and import proof files with `pas`
to populate the library. The explorer’s navigation is based on the
[Proofgold Lava explorer](https://github.com/ckaliszyk/proofgold-lava/tree/main/explorer).
