/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Embed

/-!
# The assignment-conversion unit

`program` is the unit document (`-fvcc-ast-record`) of the unit that

    lean-cc -O1 -std=gnu17 -c -x c conv.c

compiles, from this source, which reads no system header:

```c
int f(void);

int g(void) {
  char c;
  return (c = f()) >= 0;
}

int h(void) {
  int x;
  return (x = f()) >= 0;
}
```

`TrackerTheorems/VCG/Examples/CallNest.lean` (`conv_inserted`) reads the frontend's tree of
the two comparisons.
-/

namespace VerifiedCC.Logic.VCG.Examples.ConvEx

/-- The unit (module documentation). -/
def program : LeanCFrontend.Ast.Program :=
  ast_document% "{\"format\":\"cfrontend/ast\",\"version\":1,\"capabilities\":[\"sizeof-erased-vm\",\"used-\x65xternals\"],\"target\":\"x86_64-linux\",\"files\":[\"conv.c\"],\"types\":[{\"kind\":\"int\",\"k\":\"uint\",\"quals\":{\"const\":false,\"volatile\":false,\"restrict\":false},\"written\":null},{\"kind\":\"void\",\"quals\":{\"const\":false,\"volatile\":false,\"restrict\":false},\"written\":null},{\"kind\":\"pointer\",\"pointee\":1,\"quals\":{\"const\":false,\"volatile\":false,\"restrict\":false},\"written\":null},{\"kind\":\"int\",\"k\":\"int\",\"quals\":{\"const\":false,\"volatile\":false,\"restrict\":false},\"written\":null},{\"kind\":\"int\",\"k\":\"char\",\"quals\":{\"const\":false,\"volatile\":false,\"restrict\":false},\"written\":null},{\"kind\":\"function\",\"f\":{\"ret\":3,\"params\":[],\"variadic\":false,\"prototyped\":true},\"quals\":{\"const\":false,\"volatile\":false,\"restrict\":false},\"written\":null},{\"kind\":\"pointer\",\"pointee\":5,\"quals\":{\"const\":false,\"volatile\":false,\"restrict\":false},\"written\":null}],\"composites\":[{\"tag\":\"__va_list_tag\",\"isUnion\":false,\"members\":[{\"name\":\"gp_offset\",\"type\":0,\"offset\":0,\"bitField\":null,\"align\":4},{\"name\":\"fp_offset\",\"type\":0,\"offset\":4,\"bitField\":null,\"align\":4},{\"name\":\"overflow_arg_area\",\"type\":2,\"offset\":8,\"bitField\":null,\"align\":8},{\"name\":\"reg_save_area\",\"type\":2,\"offset\":16,\"bitField\":null,\"align\":8}],\"size\":24,\"align\":8,\"complete\":true,\"hasFlexibleArray\":false,\"packed\":false,\"fileScope\":true,\"inFunction\":false}],\"enums\":[],\"globals\":[],\"functions\":[{\"name\":\"f\",\"symbol\":\"f\",\"type\":{\"ret\":3,\"params\":[],\"variadic\":false,\"prototyped\":true},\"linkage\":\"\x65xternal\",\"definition\":\"none\",\"isInline\":false,\"noreturn\":false,\"alwaysInline\":false,\"noinline\":false,\"attrs\":{\"sectionName\":null,\"aliasOf\":null,\"weak\":false,\"visibility\":null,\"used\":false},\"align\":null,\"body\":null,\"loc\":[0,1,5,4],\"declLocs\":[{\"loc\":[0,1,5,4],\"scope\":\"file\",\"status\":\"declaration\",\"storage\":\"none\"}]},{\"name\":\"g\",\"symbol\":\"g\",\"type\":{\"ret\":3,\"params\":[],\"variadic\":false,\"prototyped\":true},\"linkage\":\"\x65xternal\",\"definition\":\"\x65xternal\",\"isInline\":false,\"noreturn\":false,\"alwaysInline\":false,\"noinline\":false,\"attrs\":{\"sectionName\":null,\"aliasOf\":null,\"weak\":false,\"visibility\":null,\"used\":false},\"align\":null,\"body\":{\"params\":[],\"locals\":[{\"name\":\"c\",\"source\":\"c\",\"type\":4,\"align\":1,\"loc\":[0,4,8,34]}],\"knr\":false,\"body\":{\"kind\":\"block\",\"locals\":[\"c\"],\"body\":[{\"kind\":\"init\",\"name\":\"c\",\"steps\":[]},{\"kind\":\"ret\",\"e\":{\"kind\":\"cmp\",\"type\":3,\"cat\":\"rvalue\",\"loc\":[0,5,20,56],\"op\":\"ge\",\"cmpKind\":{\"kind\":\"signed\",\"width\":32},\"lhs\":{\"kind\":\"conv\",\"type\":3,\"cat\":\"rvalue\",\"loc\":[0,5,13,49],\"convKind\":\"intPromotion\",\"e\":{\"kind\":\"assign\",\"type\":4,\"cat\":\"rvalue\",\"loc\":[0,5,13,49],\"lhs\":{\"kind\":\"var\",\"type\":4,\"cat\":\"lvalue\",\"loc\":[0,5,11,47],\"v\":{\"kind\":\"local\",\"name\":\"c\"}},\"rhs\":{\"kind\":\"conv\",\"type\":4,\"cat\":\"rvalue\",\"loc\":[0,5,16,52],\"convKind\":\"assign\",\"e\":{\"kind\":\"call\",\"type\":3,\"cat\":\"rvalue\",\"loc\":[0,5,16,52],\"fn\":{\"kind\":\"conv\",\"type\":6,\"cat\":\"rvalue\",\"loc\":[0,5,15,51],\"convKind\":\"functionDecay\",\"e\":{\"kind\":\"var\",\"type\":5,\"cat\":\"lvalue\",\"loc\":[0,5,15,51],\"v\":{\"kind\":\"global\",\"symbol\":\"f\"}}},\"args\":[],\"fnType\":{\"ret\":3,\"params\":[],\"variadic\":false,\"prototyped\":true}}}}},\"rhs\":{\"kind\":\"intConst\",\"type\":3,\"cat\":\"rvalue\",\"loc\":[0,5,23,59],\"value\":0}}}]}},\"loc\":[0,3,5,17],\"declLocs\":[{\"loc\":[0,3,5,17],\"scope\":\"file\",\"status\":\"definition\",\"storage\":\"none\"}]},{\"name\":\"h\",\"symbol\":\"h\",\"type\":{\"ret\":3,\"params\":[],\"variadic\":false,\"prototyped\":true},\"linkage\":\"\x65xternal\",\"definition\":\"\x65xternal\",\"isInline\":false,\"noreturn\":false,\"alwaysInline\":false,\"noinline\":false,\"attrs\":{\"sectionName\":null,\"aliasOf\":null,\"weak\":false,\"visibility\":null,\"used\":false},\"align\":null,\"body\":{\"params\":[],\"locals\":[{\"name\":\"x\",\"source\":\"x\",\"type\":3,\"align\":4,\"loc\":[0,9,7,84]}],\"knr\":false,\"body\":{\"kind\":\"block\",\"locals\":[\"x\"],\"body\":[{\"kind\":\"init\",\"name\":\"x\",\"steps\":[]},{\"kind\":\"ret\",\"e\":{\"kind\":\"cmp\",\"type\":3,\"cat\":\"rvalue\",\"loc\":[0,10,20,106],\"op\":\"ge\",\"cmpKind\":{\"kind\":\"signed\",\"width\":32},\"lhs\":{\"kind\":\"assign\",\"type\":3,\"cat\":\"rvalue\",\"loc\":[0,10,13,99],\"lhs\":{\"kind\":\"var\",\"type\":3,\"cat\":\"lvalue\",\"loc\":[0,10,11,97],\"v\":{\"kind\":\"local\",\"name\":\"x\"}},\"rhs\":{\"kind\":\"call\",\"type\":3,\"cat\":\"rvalue\",\"loc\":[0,10,16,102],\"fn\":{\"kind\":\"conv\",\"type\":6,\"cat\":\"rvalue\",\"loc\":[0,10,15,101],\"convKind\":\"functionDecay\",\"e\":{\"kind\":\"var\",\"type\":5,\"cat\":\"lvalue\",\"loc\":[0,10,15,101],\"v\":{\"kind\":\"global\",\"symbol\":\"f\"}}},\"args\":[],\"fnType\":{\"ret\":3,\"params\":[],\"variadic\":false,\"prototyped\":true}}},\"rhs\":{\"kind\":\"intConst\",\"type\":3,\"cat\":\"rvalue\",\"loc\":[0,10,23,109],\"value\":0}}}]}},\"loc\":[0,8,5,68],\"declLocs\":[{\"loc\":[0,8,5,68],\"scope\":\"file\",\"status\":\"definition\",\"storage\":\"none\"}]}],\"strings\":[],\"typedefs\":[],\"usedExternals\":[\"f\"],\"sections\":[[0,0]]}\n"

end VerifiedCC.Logic.VCG.Examples.ConvEx
