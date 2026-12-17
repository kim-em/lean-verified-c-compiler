-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Lean FRO, LLC.
--
-- scripts/tracker/packages/sqlite3-shell.sql: the standard input of the
-- tracker's sqlite3 shell row (programs.toml): an in-memory database,
-- built and queried so that the output depends on the shell's and the
-- library's code only (no time, no randomness, no files).
.mode list
.headers off
CREATE TABLE t(id INTEGER PRIMARY KEY, k INTEGER, name TEXT);
WITH RECURSIVE n(i) AS (SELECT 1 UNION ALL SELECT i + 1 FROM n WHERE i < 20000)
INSERT INTO t(id, k, name) SELECT i, (i * 7919) % 1000, printf('row-%05d', i) FROM n;
CREATE INDEX t_k ON t(k);
SELECT count(*), sum(k), min(name), max(name) FROM t;
SELECT k, count(*) FROM t WHERE k BETWEEN 10 AND 14 GROUP BY k ORDER BY k;
-- The aggregate's own ORDER BY: a subquery's order is not the order an
-- aggregate sees its rows in.
SELECT group_concat(id, ',' ORDER BY id) FROM (SELECT id FROM t WHERE k = 999 ORDER BY id LIMIT 5);
SELECT printf('%.3f', avg(k)), total(k) / count(*) FROM t;
UPDATE t SET name = upper(name) WHERE id % 1000 = 1;
DELETE FROM t WHERE k % 3 = 0;
SELECT count(*), count(DISTINCT k), (SELECT name FROM t WHERE id = 1001) FROM t;
.mode column
.headers on
SELECT k, length(name) AS len, substr(name, 5) AS tail FROM t WHERE id IN (1, 2, 4, 5000) ORDER BY id;
