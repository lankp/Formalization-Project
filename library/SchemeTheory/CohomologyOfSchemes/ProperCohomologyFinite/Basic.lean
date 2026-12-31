/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProperCohomologyFinite/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.AffineBase
public import SchemeTheory.CohomologyOfSchemes.FiniteDirectImageCoherent.Basic
public import SchemeTheory.Varieties.EulerChar.Cohomology

/-!
# Finiteness of cohomology and coherence of higher direct images over an affine base

Let `f : X ⟶ S` be a quasi-compact and quasi-separated morphism to an affine locally Noetherian
scheme and `F` a quasi-coherent module on `X`.  Then `Rⁿ f_* F` is coherent if and only if `Hⁿ(X,
F)` is a finite module over `Γ(S, ⊤)`.

## Main results

* `DCAG.AlgebraicGeometry.ProperCohomologyFinite.moduleFinite_cohomology_of_isCoherent`,
  `DCAG.AlgebraicGeometry.ProperCohomologyFinite.isCoherent_of_moduleFinite_cohomology`: the two
  implications.
* `AlgebraicGeometry.finiteDimensional_cohomologyOverField_of_isCoherent_rightDerived`: over a
  field, `Hⁿ(X, F)` is finite-dimensional if `Rⁿ f_* F` is coherent.
* `AlgebraicGeometry.finiteDimensional_cohomologyOverField_of_isFinite`: the cohomology of a
  coherent module on a scheme finite over a field is finite-dimensional.

## References

* [Stacks Project, Tag 02O6](https://stacks.math.columbia.edu/tag/02O6)
* [Stacks Project, Tag 01XK](https://stacks.math.columbia.edu/tag/01XK)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry
open DCAG.Cohomology.AffineBase
open DCAG.AlgebraicGeometry.CoherenceCriteria
open DCAG.AlgebraicGeometry.CoherentTFAE
open DCAG.AlgebraicGeometry.FiniteDirectImageCoherent

universe u

namespace DCAG.AlgebraicGeometry.ProperCohomologyFinite

/-! ### Transport of finiteness along a surjective ring map -/

/-- Let `R → A` be a surjective homomorphism of rings.  A finite module over `A` is finite over `R`.
-/
theorem moduleFinite_compHom_of_surjective {R A : Type u} [CommRing R] [CommRing A]
    (ψ : R →+* A) (hψ : Function.Surjective ψ) (M : Type u) [AddCommGroup M] [Module A M]
    [Module.Finite A M] : @Module.Finite R M _ _ (Module.compHom M ψ) := by
  let _ : Module R M := Module.compHom M ψ
  let _ : Algebra R A := ψ.toAlgebra
  have : Module.Finite R A := Module.Finite.of_surjective (Algebra.linearMap R A) hψ
  have : IsScalarTower R A M := ⟨fun x a m => by
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
    exact mul_smul (ψ x) a m⟩
  exact Module.Finite.trans A M

/-! ### Cohomology and higher direct images over an affine base -/

variable {X S : Scheme.{u}} (f : X ⟶ S) [AlgebraicGeometry.QuasiCompact f]
  [AlgebraicGeometry.QuasiSeparated f] [AlgebraicGeometry.IsAffine S]

/-- The global sections of `Rⁿ f_* F` are `Hⁿ(X, F)`, as modules over `Γ(S, ⊤)`
([Stacks, Tag 01XK]). -/
noncomputable def cohomologyIsoSectionsRightDerived (F : X.Modules) [F.IsQuasicoherent] (n : ℕ) :
    (ModuleCat.restrictScalars f.appTop.hom).obj
        (((moduleGlobalSections X).rightDerived n).obj F) ≅
      (moduleGlobalSections S).obj (((Scheme.Modules.pushforward f).rightDerived n).obj F) :=
  (sectionsRightDerivedPushforwardIso f n).app
    (⟨F, inferInstance⟩ : (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory)

/-- If `S` is affine and `Rⁿ f_* F` is coherent, then `Hⁿ(X, F)` is a finite module over `Γ(S, ⊤)`.
-/
theorem moduleFinite_cohomology_of_isCoherent (F : X.Modules) [F.IsQuasicoherent] (n : ℕ)
    (h : (((Scheme.Modules.pushforward f).rightDerived n).obj F).IsCoherent) :
    Module.Finite Γ(S, ⊤) ((ModuleCat.restrictScalars f.appTop.hom).obj
      (((moduleGlobalSections X).rightDerived n).obj F)) := by
  obtain ⟨hqc, hft⟩ := isQuasicoherent_isFiniteType_of_isCoherent
    (((Scheme.Modules.pushforward f).rightDerived n).obj F)
  have := hqc
  have := hft
  have hfin : Module.Finite Γ(S, ⊤)
      ((moduleGlobalSections S).obj (((Scheme.Modules.pushforward f).rightDerived n).obj F)) :=
    AlgebraicGeometry.moduleFinite_sections_on_affine
      (((Scheme.Modules.pushforward f).rightDerived n).obj F) ⊤ (isAffineOpen_top S)
  exact Module.Finite.equiv (cohomologyIsoSectionsRightDerived f F n).toLinearEquiv.symm

/-- If `S` is affine and locally Noetherian and `Hⁿ(X, F)` is a finite module over `Γ(S, ⊤)`, then
`Rⁿ f_* F` is coherent. -/
theorem isCoherent_of_moduleFinite_cohomology [IsLocallyNoetherian S] (F : X.Modules)
    [F.IsQuasicoherent] (n : ℕ)
    (h : Module.Finite Γ(S, ⊤) ((ModuleCat.restrictScalars f.appTop.hom).obj
      (((moduleGlobalSections X).rightDerived n).obj F))) :
    (((Scheme.Modules.pushforward f).rightDerived n).obj F).IsCoherent := by
  have hsec : Module.Finite Γ(S, ⊤)
      ((moduleGlobalSections S).obj (((Scheme.Modules.pushforward f).rightDerived n).obj F)) :=
    Module.Finite.equiv (cohomologyIsoSectionsRightDerived f F n).toLinearEquiv
  have hft : (((Scheme.Modules.pushforward f).rightDerived n).obj F).IsFiniteType :=
    isFiniteType_of_cover_isFiniteTildeOn
      (((Scheme.Modules.pushforward f).rightDerived n).obj F)
      (fun _ : PUnit.{u + 1} => (⊤ : S.Opens)) (IsOpenCover.mk iSup_const)
      (fun _ => isAffineOpen_top S)
      (fun _ => isFiniteTildeOn_of_moduleFinite_sections _ ⟨⊤, isAffineOpen_top S⟩ hsec)
  have := hft
  exact isCoherent_of_isQuasicoherent_of_isFiniteType _

end DCAG.AlgebraicGeometry.ProperCohomologyFinite

namespace AlgebraicGeometry

open DCAG.AlgebraicGeometry.ProperCohomologyFinite

/-! ### The field case, in the spelling the Euler characteristic uses -/

/-- The vector space `Hⁿ(X, F)` over `k` is obtained from the module over `Γ(X, ⊤)` by restriction
of scalars along `k → Γ(Spec k, ⊤) → Γ(X, ⊤)`. -/
theorem cohomologyOverField_eq_restrictScalars_appTop (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (F : X.Modules) (n : ℕ) :
    cohomologyOverField k f F n =
      (ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom).obj
        (((moduleGlobalSections X).rightDerived n).obj F) := by
  exact congrArg (fun φ : Γ(Spec (.of k), ⊤) ⟶ Γ(X, ⊤) ↦
    (ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ φ).hom).obj
      (((moduleGlobalSections X).rightDerived n).obj F)) (Scheme.Hom.app_eq_appLE f).symm

/-- Let `f : X ⟶ Spec k` be quasi-compact and quasi-separated, `k` a field.  If `Rⁿ f_* F` is
coherent, then `Hⁿ(X, F)` is finite-dimensional over `k`. -/
theorem finiteDimensional_cohomologyOverField_of_isCoherent_rightDerived (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [QuasiCompact f] [QuasiSeparated f] (F : X.Modules)
    [F.IsQuasicoherent] (n : ℕ)
    (h : (((Scheme.Modules.pushforward f).rightDerived n).obj F).IsCoherent) :
    FiniteDimensional k (cohomologyOverField k f F n) := by
  rw [cohomologyOverField_eq_restrictScalars_appTop k f F n]
  have hA := moduleFinite_cohomology_of_isCoherent f F n h
  have hsurj : Function.Surjective (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2
  exact moduleFinite_compHom_of_surjective
    (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom hsurj
    ((ModuleCat.restrictScalars f.appTop.hom).obj
      (((moduleGlobalSections X).rightDerived n).obj F))

/-- **Stacks 02O6.** The cohomology of a coherent module on a scheme finite over a field `k` is
finite-dimensional over `k`. -/
theorem finiteDimensional_cohomologyOverField_of_isFinite (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsFinite f] (F : X.Modules) [F.IsCoherent]
    (n : ℕ) : FiniteDimensional k (cohomologyOverField k f F n) := by
  have := SheafOfModules.isQuasicoherent_of_isCoherent F
  exact finiteDimensional_cohomologyOverField_of_isCoherent_rightDerived k f F n
    (DCAG.AlgebraicGeometry.FiniteDirectImageCoherent.isCoherent_rightDerived_of_isFinite
      f F n)

end AlgebraicGeometry

end
