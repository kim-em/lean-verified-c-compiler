-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) the lean-verified-c-compiler contributors
--
-- bench/lua/objects.lua: a Lua workload for bench/run.py, exercising
-- metatables, method calls, closures, coroutines, floating point and a
-- small bytecode interpreter written in Lua. Original work.
-- Usage: lua objects.lua <scale>. Output is deterministic.

local scale = tonumber(arg and arg[1]) or 1

-- 1. A 2-D vector class with metamethods.
local Vec = {}
Vec.__index = Vec
local function vec(x, y) return setmetatable({ x = x, y = y }, Vec) end
Vec.__add = function(a, b) return vec(a.x + b.x, a.y + b.y) end
Vec.__sub = function(a, b) return vec(a.x - b.x, a.y - b.y) end
Vec.__mul = function(a, k) return vec(a.x * k, a.y * k) end
function Vec:dot(b) return self.x * b.x + self.y * b.y end
function Vec:len() return math.sqrt(self:dot(self)) end

local function orbit(steps)
  local p, v = vec(1.0, 0.0), vec(0.0, 1.0)
  local dt = 0.001
  for _ = 1, steps do
    local r = p:len()
    local a = p * (-1.0 / (r * r * r))
    v = v + a * dt
    p = p + v * dt
  end
  return string.format("%.6f %.6f", p.x, p.y)
end

-- 2. Closures and upvalues.
local function counters(n)
  local fs = {}
  for i = 1, 64 do
    local c = i
    fs[i] = function(d) c = (c * 33 + d) % 65521; return c end
  end
  local acc = 0
  for k = 1, n do acc = (acc + fs[k % 64 + 1](k)) % 65521 end
  return acc
end

-- 3. Coroutines: a generator of Collatz trajectory lengths.
local function collatz(limit)
  local gen = coroutine.wrap(function()
    for start = 1, limit do
      local x, len = start, 1
      while x ~= 1 do
        if x % 2 == 0 then x = x // 2 else x = 3 * x + 1 end
        len = len + 1
      end
      coroutine.yield(start, len)
    end
  end)
  local best, bestlen = 0, 0
  for _ = 1, limit do
    local s, l = gen()
    if l > bestlen then best, bestlen = s, l end
  end
  return best, bestlen
end

-- 4. A tiny register machine, interpreted with a dispatch table.
local LOADK, ADD, MUL, MOD, JNZ, HALT = 1, 2, 3, 4, 5, 6
local exec = {
  [ADD] = function(r, a, b, c) r[a] = r[b] + r[c] end,
  [MUL] = function(r, a, b, c) r[a] = r[b] * r[c] end,
  [MOD] = function(r, a, b, c) r[a] = r[b] % r[c] end,
}
local function run(code)
  local r, pc = {}, 1
  while true do
    local op, a, b, c = code[pc], code[pc + 1], code[pc + 2], code[pc + 3]
    if op == LOADK then
      r[a] = b
    elseif op == JNZ then
      if r[a] ~= 0 then pc = b - 4 end
    elseif op == HALT then
      return r[a]
    else
      exec[op](r, a, b, c)
    end
    pc = pc + 4
  end
end
-- acc = 1; for i = n downto 1: acc = (acc * 31 + i) % 1000003
local function program(n)
  return {
    LOADK, 1, 1, 0,        -- pc 1:  r1 = acc = 1
    LOADK, 2, n, 0,        -- pc 5:  r2 = i = n
    LOADK, 3, 31, 0,       -- pc 9:  r3 = 31
    LOADK, 4, 1000003, 0,  -- pc 13: r4 = p
    LOADK, 5, -1, 0,       -- pc 17: r5 = -1
    MUL, 1, 1, 3,          -- pc 21: loop: acc = acc * 31
    ADD, 1, 1, 2,          --        acc = acc + i
    MOD, 1, 1, 4,          --        acc = acc % p
    ADD, 2, 2, 5,          --        i = i - 1
    JNZ, 2, 21, 0,         --        if i ~= 0 goto loop
    HALT, 1, 0, 0,
  }
end
local function vm(n)
  local got = run(program(n))
  local want = 1
  for i = n, 1, -1 do want = (want * 31 + i) % 1000003 end
  assert(got == want, "register machine disagrees with direct computation")
  return got
end

local o, c, best, bestlen, m
for _ = 1, scale do
  o = orbit(200000)
  c = counters(300000)
  best, bestlen = collatz(30000)
  m = vm(200000)
end
print("orbit", o)
print("closures", c)
print("collatz", best, bestlen)
print("vm", m)
