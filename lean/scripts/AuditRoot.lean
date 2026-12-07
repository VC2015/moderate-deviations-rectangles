import ModerateDeviations.Root
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let (_, axioms) := ((Lean.CollectAxioms.collect ``ModerateDeviations.root).run env).run {}
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in axioms.axioms do
    unless allowed.contains name do
      throwError "Lemma 2.1 depends on unexpected axiom {name}"
  logInfo m!"Lemma 2.1 transitive axioms: {axioms.axioms}"

set_option pp.all true in
#print ModerateDeviations.root
