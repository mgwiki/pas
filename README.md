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
