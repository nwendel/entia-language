/-!
# Names (SPEC.md §11)

The one definition that the reference evaluator (`Entia.Core.Value`,
`Entia.Core.Eval`) shares with the Core IR (`Entia.Core.Syntax`). It has
no imports, so `entia check --certify` can hand these files to `lean` as
they are (SPEC.md §7.42.6.2). TRUSTED DEFINITION.
-/

namespace Entia.Core

abbrev Name := String

end Entia.Core
