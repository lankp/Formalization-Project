/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ExtensionByZeroQuasiCompact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ExtensionByZeroUnit
public import Preliminaries.SitesAndSheaves.QuasiCompact
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Preliminaries.Tags.StacksAttribute

/-!
# Coverings of a quasi-compact object and the extension by zero of the structure sheaf

Let `(C, O)` be a ringed site, let `U` be an object of `C` and let `{U_i → U}_{i ∈ I}` be a
covering of `U`. Stacks 0G1W asserts that if `U` is quasi-compact then there is a *finite*
subset `I' ⊆ I` for which the sequence

`⊕_{i, i' ∈ I'} j_{U_i ×_U U_{i'}!} O_{U_i ×_U U_{i'}} ⟶ ⊕_{i ∈ I'} j_{U_i!} O_{U_i} ⟶
  j_{U!} O_U ⟶ 0`

is exact. **This file proves the right-hand half of that assertion**: exactness at `j_{U!} O_U`,
i.e. that `⊕_{i ∈ I'} j_{U_i!} O_{U_i} ⟶ j_{U!} O_U` is an epimorphism. Exactness in the middle
is not proved here; it needs the fibre products `U_i ×_U U_{i'}` to exist and the sheaf-axiom
exactness of Stacks 0G1L, neither of which the surjectivity half uses.

The proof is Stacks' own, and it is short because it never mentions local surjectivity. In a
preadditive category a morphism is an epimorphism exactly when it is left-cancellable, so the
assertion is about the morphisms *out of* `j_{U!} O_U`; and Stacks 0G1V — available here as
`DCAG.SheafOfModules.extensionByZeroUnitHomEquiv` — says those are the sections of the target
over `U`, with `DCAG.SheafOfModules.extensionByZeroUnitHomEquiv_map` saying that composing
with `j_{U_i!} O_{U_i} ⟶ j_{U!} O_U` restricts the section to `U_i`. So "the family is jointly
epimorphic" *is* the separatedness half of the sheaf axiom for the target, and it holds for
**every** covering family, finite or not. Quasi-compactness enters at one point only: it
produces a finite subfamily which is still a covering.

## Main results

* `DCAG.SheafOfModules.isSeparated_presheaf` and
  `DCAG.SheafOfModules.eq_of_map_eq_of_sieve₀_mem`: the separatedness half of the sheaf axiom
  for a sheaf of modules, in the form "two sections which agree after restriction along the
  members of a covering family agree".

## Implementation notes

**Why there is no finiteness hypothesis on the covering family in the middle results.** The
Hom-side argument gives the epimorphism for an arbitrary covering family; the finite subfamily
is extracted afterwards. Stating the general form separately is what keeps quasi-compactness out
of the sheaf-theoretic step, and it is the form a consumer with an already-finite covering wants.

**Index universes.** `CategoryTheory.GrothendieckTopology.IsQuasiCompactObject` quantifies over
families indexed by `Type (max u₁ v₁)`, because every covering sieve of an object is generated
by a family indexed by that type; the covering families here therefore carry that index type,
which is forced by the definition and not a choice. The coproduct of the corresponding family of
sheaves of modules then exists: `SheafOfModules.{max u₁ v₁ w t} R` has colimits of every shape
in `Type (max u₁ v₁)`, since `PresheafOfModules` does and the module universe dominates
`max u₁ v₁`.

**Why the sheafification instances are re-derived.** The module universe is
`max u₁ v₁ w t`, which is the universe `DCAG.SheafOfModules.extensionByZeroUnit` already uses;
at that universe `HasSheafify J AddCommGrpCat` and `J.WEqualsLocallyBijective AddCommGrpCat` are
not hypotheses but theorems, because the site is essentially small there. The two local
instances below are exactly that derivation. They duplicate two `private` declarations of
`Preliminaries.ModulesOnSites.Sheaf.ExtensionByZeroUnit`, which a public declaration
of another module cannot refer to; if those are ever made public this file should cite them
instead.

**`PreZeroHypercover.Hom.sieve₀_le_sieve₀` is what makes the quasi-compactness extraction four
lines.** The refinement `𝒱 ⟶ 𝒰` supplied by quasi-compactness has finite index image, and
rewriting it as a refinement of the *restricted* family `{U_i → U}_{i ∈ I'}` — same `h₀`, same
`w₀`, with the index map factored through the range — turns the conclusion into a single
application of that Mathlib lemma. The analogous statement in
`Preliminaries.SitesAndSheaves.QuasiCompact.ObjectsAndColimits` is `private`.

## References

* [Stacks Project, Tag 0G1W](https://stacks.math.columbia.edu/tag/0G1W)
* [Stacks Project, Tag 0G1V](https://stacks.math.columbia.edu/tag/0G1V)
* [Stacks Project, Tag 090H](https://stacks.math.columbia.edu/tag/090H)
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u₁ v₁ w t

namespace DCAG.SheafOfModules

/-! ### Separatedness of a sheaf of modules -/

section Separated

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

/-- The presheaf of sets of sections of a sheaf of modules is separated for the topology. -/
theorem isSeparated_presheaf (N : SheafOfModules.{t} R) :
    Presieve.IsSeparated J (N.val.presheaf ⋙ forget AddCommGrpCat.{t}) :=
  ((isSheaf_iff_isSheaf_of_type ..).1
    ((sheafCompose J (forget AddCommGrpCat.{t})).obj ⟨_, N.isSheaf⟩).2).isSeparated

end Separated

end DCAG.SheafOfModules

end
