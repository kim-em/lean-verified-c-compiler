-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) the lean-verified-c-compiler contributors
--
-- bench/lua/tables.lua: a Lua workload for bench/run.py, exercising the
-- interpreter's table, integer, string and sort paths. Original work.
-- Usage: lua tables.lua <scale>. Output is deterministic; it never depends
-- on pairs() order or on addresses.

local scale = tonumber(arg and arg[1]) or 1

-- 1. Sieve of Eratosthenes (array part of tables, integer loops).
local function sieve(n)
  local composite = {}
  for i = 1, n do composite[i] = false end
  local count = 0
  for i = 2, n do
    if not composite[i] then
      count = count + 1
      for j = i * i, n, i do composite[j] = true end
    end
  end
  return count
end

-- 2. A 64-bit linear congruential generator, integer arithmetic only.
local state = 88172645463325252
local function rand(m)
  state = state * 6364136223846793005 + 1442695040888963407
  return ((state >> 33) % m) + 1
end

-- 3. Sorting with and without a comparator.
local function sorts(n)
  local a, b = {}, {}
  for i = 1, n do
    a[i] = rand(1000000)
    b[i] = { key = rand(1000), id = i }
  end
  table.sort(a)
  table.sort(b, function(x, y)
    if x.key ~= y.key then return x.key < y.key end
    return x.id < y.id
  end)
  local h = 0
  for i = 1, n, 7 do h = (h * 31 + a[i] + b[i].id) % 4294967291 end
  return h
end

-- 4. Hash part of tables with string keys.
local function hashing(n)
  local t = {}
  for i = 1, n do t["k" .. (i * 7919 % n)] = i end
  local hits, sum = 0, 0
  for i = 1, n, 3 do
    local v = t["k" .. i]
    if v then hits = hits + 1; sum = (sum + v) % 1000003 end
  end
  local removed = 0
  for i = 1, n, 2 do
    if t["k" .. i] ~= nil then t["k" .. i] = nil; removed = removed + 1 end
  end
  local left = 0
  for _ in pairs(t) do left = left + 1 end
  return hits, sum, removed, left
end

-- 5. String building, formatting and pattern matching.
local function strings(n)
  local parts = {}
  for i = 1, n do
    parts[#parts + 1] = string.format("%d:%x;", i, i * 2654435761 % 4294967296)
  end
  local s = table.concat(parts)
  local digits = select(2, s:gsub("%d", ""))
  local fields = 0
  for a, b in s:gmatch("(%d+):(%x+);") do
    if #a <= #b then fields = fields + 1 end
  end
  local up = s:sub(1, 64):upper():reverse()
  return #s, digits, fields, up
end

local primes, sorted, hits, sum, removed, left, len, digits, fields, up
for _ = 1, scale do
  primes = sieve(200000)
  sorted = sorts(20000)
  hits, sum, removed, left = hashing(50000)
  len, digits, fields, up = strings(20000)
end
print("primes", primes)
print("sorted", sorted)
print("hashing", hits, sum, removed, left)
print("strings", len, digits, fields, up)
