/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjTwistPowers/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import SchemeTheory.PropertiesOfSchemes.InvertibleRankOneScheme.Basic
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.MorphismsOfSchemes.Unramified.Properties
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.ResidueField
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Criteria
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.DegreeSection
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjChain.EventualSurjective
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Assembled
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistEpi.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistCompare.Twist
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.Basic
public import SchemeTheory.ConstructionsOfSchemes.GoodOpenClose.Basic
public import Preliminaries.SheavesOfModules.ProjTwistMono.Trivialized
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AssociatedSheafComparison
public import Preliminaries.ModulesOnSites.Sheaf.TensorExteriorSymmetricAlgebras
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerSheafification
public import Preliminaries.CommutativeAlgebra.Ideal.GoingUpGoingDown.Defs
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Mathlib.CategoryTheory.Idempotents.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.TwistPowers
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmple.TensorPower
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The tensor powers of the twisting sheaf

Let `𝒜` be an `ℕ`-graded ring generated in degree one over `𝒜 0`.  On `Proj 𝒜`, `𝒪(1) ^⊗ n ≅ 𝒪(n)`
for `n : ℤ`.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjTwistPowers.tensorPowModuleIsoTwistingSheaf`: this isomorphism.
* `DCAG.AlgebraicGeometry.ProjTwistPowers.twistRight`: the functor `- ⊗ 𝒪(1)`.
* `DCAG.AlgebraicGeometry.ProjTwistPowers.twistMulIso`: the multiplication `𝒪(n) ⊗ 𝒪(1) ≅ 𝒪(n + 1)`.

## Main results

* `DCAG.AlgebraicGeometry.ProjTwistPowers.isEquivalence_twistRight`: the functor `- ⊗ 𝒪(1)` is an
  equivalence.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01MS](https://stacks.math.columbia.edu/tag/01MS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj

universe u v w

namespace DCAG.AlgebraicGeometry.ProjTwistPowers

/-! ### The abstract shift principle -/

/-- Let `G` be a fully faithful functor and `A`, `B` two families of objects indexed by `ℤ` with `G
(A n) ≅ A (n + 1)` and `G (B n) ≅ B (n + 1)`.  If `A k ≅ B k` for one `k`, then `A n ≅ B n` for all
`n`. -/
theorem nonempty_iso_of_shift {C : Type u} [Category.{v} C] (G : C ⥤ C) [G.Full] [G.Faithful]
    (A B : ℤ → C) (a : ∀ n : ℤ, G.obj (A n) ≅ A (n + 1))
    (b : ∀ n : ℤ, G.obj (B n) ≅ B (n + 1)) {k : ℤ} (e : A k ≅ B k) :
    ∀ n : ℤ, Nonempty (A n ≅ B n) := by
  have main : ∀ m : ℤ, Nonempty (A (k + m) ≅ B (k + m)) := by
    intro m
    induction m using Int.induction_on with
    | zero =>
        exact ⟨(by rw [add_zero] : A (k + 0) = A k) ▸
          (by rw [add_zero] : B (k + 0) = B k) ▸ e⟩
    | succ i ih =>
        obtain ⟨f⟩ := ih
        have hk : k + ((i : ℤ) + 1) = (k + (i : ℤ)) + 1 := by ring
        exact ⟨hk ▸ ((a (k + (i : ℤ))).symm ≪≫ G.mapIso f ≪≫ b (k + (i : ℤ)))⟩
    | pred i ih =>
        obtain ⟨f⟩ := ih
        have hk : (k + (-(i : ℤ) - 1)) + 1 = k + (-(i : ℤ)) := by ring
        exact ⟨G.preimageIso (a (k + (-(i : ℤ) - 1)) ≪≫ (hk ▸ f) ≪≫
          (b (k + (-(i : ℤ) - 1))).symm)⟩
  intro n
  have := main (n - k)
  rwa [show k + (n - k) = n by ring] at this

/-! ### Tensoring by `𝒪(1)` on an absolute `Proj` -/

variable {S : Type u} [CommRing S] {σ : Type w} [SetLike σ S] [AddSubgroupClass σ S]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- The structure presheaf of rings of `Proj 𝒜` is a sheaf; reducible, for the unification of module
categories. -/
abbrev projSheafCond :
    Presheaf.IsSheaf (Opens.grothendieckTopology (AlgebraicGeometry.Proj 𝒜))
      (ringPresheaf (AlgebraicGeometry.Proj
        𝒜).presheaf) :=
  DCAG.SheafInternalHom.isSheaf_structureRingPresheaf (AlgebraicGeometry.Proj 𝒜)

/-- The functor `- ⊗ 𝒪(1)` on the modules on `Proj 𝒜`. -/
@[ega "II 2.5.10" "(2.5.10.2), special case"]
def twistRight : (AlgebraicGeometry.Proj 𝒜).Modules ⥤ (AlgebraicGeometry.Proj 𝒜).Modules :=
  ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, u, u}
    ⟨(AlgebraicGeometry.Proj 𝒜).presheaf,
      Presheaf.isSheaf_of_isSheaf_comp _ ((AlgebraicGeometry.Proj 𝒜).presheaf)
        (forget₂ CommRingCat RingCat) ((projSheafCond 𝒜))⟩).flip.obj ((twistingSheaf 𝒜 1)))

/-- The value of `twistRight` at `A` is `A ⊗ 𝒪(1)`. -/
theorem twistRight_obj (A : (AlgebraicGeometry.Proj 𝒜).Modules) :
    (twistRight 𝒜).obj A =
      DCAG.RelativeVeryAmple.tensorModules (AlgebraicGeometry.Proj 𝒜) A (twistingSheaf 𝒜 1) :=
  rfl

/-- If `𝒜` is generated in degree one over `𝒜 0`, the functor `- ⊗ 𝒪(1)` is an equivalence. -/
@[ega "II 3.2.5" "special case"]
theorem isEquivalence_twistRight (hgen : Algebra.adjoin (𝒜 0) ((𝒜 1 : Set S)) = ⊤) :
    (twistRight 𝒜).IsEquivalence :=
  let : DCAG.SheafOfModules.IsInvertible (AlgebraicGeometry.Proj 𝒜).presheaf
      (projSheafCond 𝒜) (twistingSheaf 𝒜 1) :=
    TwistMapsInvertible.isInvertibleModule_twistingSheaf_of_adjoin 𝒜 hgen 1
  DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor _ _ _

/-- If `𝒜` is generated in degree one over `𝒜 0`, the multiplication is an isomorphism `𝒪(n) ⊗ 𝒪(1)
≅ 𝒪(n + 1)`. -/
@[ega "II 2.5.14" "special case"]
def twistMulIso (hgen : Algebra.adjoin (𝒜 0) ((𝒜 1 : Set S)) = ⊤) (n : ℤ) :
    (twistRight 𝒜).obj (twistingSheaf 𝒜 n) ≅ twistingSheaf 𝒜 (n + 1) :=
  @asIso _ _ _ _ (ProjInvertibleLocus.twistMultiplicationMap 𝒜 n 1)
    (ProjRepresentsF1.isIso_twistMultiplicationMap_of_adjoin 𝒜 hgen n 1)

variable [DCAG.Ample.IsInvertibleModule (AlgebraicGeometry.Proj 𝒜) (twistingSheaf 𝒜 1)]

/-- The isomorphism `𝒪(1) ^⊗ n ⊗ 𝒪(1) ≅ 𝒪(1) ^⊗ (n + 1)`. -/
def twistPowSuccIso (n : ℤ) :
    (twistRight 𝒜).obj
        (DCAG.Ample.tensorPowModule (AlgebraicGeometry.Proj 𝒜) (twistingSheaf 𝒜 1) n) ≅
      DCAG.Ample.tensorPowModule (AlgebraicGeometry.Proj 𝒜) (twistingSheaf 𝒜 1) (n + 1) :=
  eqToIso (twistRight_obj 𝒜
      (DCAG.Ample.tensorPowModule (AlgebraicGeometry.Proj 𝒜) (twistingSheaf 𝒜 1) n)) ≪≫
    (DCAG.RelativeVeryAmple.tensorModulesMapIso (AlgebraicGeometry.Proj 𝒜) (Iso.refl _)
        (DCAG.Ample.tensorPowModuleOneIso (AlgebraicGeometry.Proj 𝒜)
          (twistingSheaf 𝒜 1)).symm ≪≫
      DCAG.Ample.tensorPowModuleAddIso (AlgebraicGeometry.Proj 𝒜) (twistingSheaf 𝒜 1) n 1)

/-! ### The identification -/

/-- Let `𝒜` be generated in degree one over `𝒜 0`.  The isomorphism `𝒪(1) ^⊗ n ≅ 𝒪(n)` on `Proj 𝒜`,
`n : ℤ`. -/
@[ega "II 2.5.14" "(2.5.14.2)"]
def tensorPowModuleIsoTwistingSheaf (hgen : Algebra.adjoin (𝒜 0) ((𝒜 1 : Set S)) = ⊤) (n : ℤ) :
    DCAG.Ample.tensorPowModule (AlgebraicGeometry.Proj 𝒜) (twistingSheaf 𝒜 1) n ≅
      twistingSheaf 𝒜 n :=
  let := isEquivalence_twistRight 𝒜 hgen
  (nonempty_iso_of_shift (twistRight 𝒜)
    (fun m => DCAG.Ample.tensorPowModule (AlgebraicGeometry.Proj 𝒜) (twistingSheaf 𝒜 1) m)
    (fun m => twistingSheaf 𝒜 m) (fun m => twistPowSuccIso 𝒜 m) (fun m => twistMulIso 𝒜 hgen m)
    (k := 1)
    (DCAG.Ample.tensorPowModuleOneIso (AlgebraicGeometry.Proj 𝒜) (twistingSheaf 𝒜 1)) n).some

end DCAG.AlgebraicGeometry.ProjTwistPowers

end
