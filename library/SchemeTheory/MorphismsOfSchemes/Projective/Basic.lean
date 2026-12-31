/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Projective/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Preliminaries.DifferentialGradedSheaves.SheafSymmetricAlgebra.Transport
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraSheafification
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerSheafification
public import Preliminaries.SheavesOfModules.AffineSymmetricAlgebra.BaseChange
public import Preliminaries.SheavesOfModules.AffineSymmetricAlgebra.GradedPieces
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Assembled
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.Bridge
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.Scheme
public import SchemeTheory.ConstructionsOfSchemes.SymAlgebraQcohPieces.Basic
public import SchemeTheory.EtaleMorphismsOfSchemes.RelativeProjSeparated

/-!
# Projective morphisms

## Main definitions

* `AlgebraicGeometry.IsProjective`: a morphism `X ⟶ S` is projective if `X` has a closed immersion
  over `S` into the projective bundle `𝐏(ℰ)` of a quasi-coherent `𝒪_S`-module `ℰ` of finite type.
* `AlgebraicGeometry.IsLocallyProjective`: the morphism is projective over the members of an open
  covering of `S`.

## References

* [Stacks Project, Tag 01W8](https://stacks.math.columbia.edu/tag/01W8)
-/

@[expose] public section

open CategoryTheory
open DCAG.SymGraded

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- A morphism `f : X ⟶ S` is projective if there are a quasi-coherent `𝒪_S`-module `ℰ` of finite
type and a closed immersion `X ⟶ 𝐏(ℰ)` over `S` ([Stacks, Tag 01W8]). -/
@[stacks 01W8 "projective", ega "II 5.5.2"]
def IsProjective (f : X ⟶ S) : Prop :=
  ∃ (E : S.Modules) (_ : E.IsQuasicoherent) (_ : E.IsFiniteType)
      (hqc : IsQuasicoherentPieces E) (i : X ⟶ (schemeProjectiveBundle E hqc).scheme),
    IsClosedImmersion i ∧ i ≫ (schemeProjectiveBundle E hqc).toBase = f

/-- A morphism `X ⟶ S` with a closed immersion `X ⟶ 𝐏(ℰ)` over `S`, for `ℰ` quasi-coherent of finite
type, is projective. -/
theorem isProjective_of_isClosedImmersion (E : S.Modules) [E.IsQuasicoherent] [E.IsFiniteType]
    (i : X ⟶ (schemeProjectiveBundle E (isQuasicoherentPieces_of_isQuasicoherent E)).scheme)
    [IsClosedImmersion i] {f : X ⟶ S}
    (hf : i ≫ (schemeProjectiveBundle E
      (isQuasicoherentPieces_of_isQuasicoherent E)).toBase = f) :
    IsProjective f :=
  ⟨E, ‹E.IsQuasicoherent›, ‹E.IsFiniteType›, isQuasicoherentPieces_of_isQuasicoherent E, i,
    ‹IsClosedImmersion i›, hf⟩

/-- A morphism `f : X ⟶ S` is locally projective if `S` has an open covering over whose members `f`
is projective ([Stacks, Tag 01W8]). -/
@[stacks 01W8 "locally projective"]
def IsLocallyProjective (f : X ⟶ S) : Prop :=
  ∃ (ι : Type u) (U : ι → S.Opens), (⨆ i, U i) = ⊤ ∧ ∀ i, IsProjective (f ∣_ U i)

end AlgebraicGeometry
