/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/PseudoCoherentRelative/TildeFiniteFree.lean
StacksFrontier/Homology/PseudoCoherentRelative/TildeRetract.lean
StacksFrontier/Topology/Sheaves/Cohomology/StrictlyPerfect/AffineFiniteProjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
public import Mathlib.CategoryTheory.Retract
public import Mathlib.RingTheory.Ideal.Span
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.FiniteFreeSummands
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.FiniteProjective
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits

/-!
# Finite free and finite projective modules on an affine scheme

Let `M^~` be the sheaf on `Spec R` of an `R`-module `M`.

## Main definitions

* `DCAG.AffineTilde.finiteFreeIsoTilde`: the finite free `𝒪_{Spec R}`-module of rank `n` is
  `(R^n)^~`.

## Main results

* `DCAG.AffineTilde.exists_finiteProjective_tilde_of_retract`: a direct summand of `M^~`, for `M`
  finite projective, is `N^~` for a finite projective module `N`.
* `DCAG.AffineTilde.isDirectSummandOfFiniteFree_tilde_of_projective`: for `N` finite projective,
  `N^~` is a direct summand of a finite free module.
* `DCAG.AffineTilde.isStrictlyPerfect_tildeComplex_of_projective`: the complex `E^~` of a bounded
  complex `E` of finite projective `R`-modules is strictly perfect.

## Implementation notes

The type `DCAG.StrictlyPerfect.OXMod (Spec R).toRingedSpace`, for which strictly perfect complexes
are defined, is `(Spec R).Modules` with another instance of `Category`.  So a retract in one of the
two categories is written as a retract in the other by its components.

## References

* [Stacks Project, Tag 08C4](https://stacks.math.columbia.edu/tag/08C4)
* [Stacks Project, Tag 0BCI](https://stacks.math.columbia.edu/tag/0BCI)
* [Stacks Project, Tag 00NX](https://stacks.math.columbia.edu/tag/00NX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe v u v₁ u₁

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- If `X` is a retract of `Y` with `i : X ⟶ Y` and `r : Y ⟶ X`, then `r` is the cokernel of
`𝟙 Y - r ≫ i`. -/
def Retract.isColimitCokernelCofork [Preadditive C] {X Y : C} (h : Retract X Y) :
    IsColimit (CokernelCofork.ofπ (f := 𝟙 Y - h.r ≫ h.i) h.r (by simp [h.retract])) :=
  Limits.CokernelCofork.IsColimit.ofπ _ _ (fun {_} k _ ↦ h.i ≫ k)
    (fun {_} k hk ↦ by
      rw [Preadditive.sub_comp, Category.id_comp, sub_eq_zero] at hk
      simpa only [Category.assoc] using hk.symm)
    (fun {_} _ _ m hm ↦ by rw [← Category.id_comp m, ← h.retract, Category.assoc, hm])

/-- If `X` is a retract of `Y` with `i : X ⟶ Y` and `r : Y ⟶ X`, then `X` is isomorphic to the
cokernel of `𝟙 Y - r ≫ i`. -/
def Retract.cokernelIso [Preadditive C] [HasCokernels C] {X Y : C} (h : Retract X Y) :
    cokernel (𝟙 Y - h.r ≫ h.i) ≅ X :=
  IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel _) h.isColimitCokernelCofork

/-- A fully faithful functor reflects retracts. -/
def Functor.FullyFaithful.retract {D : Type u₁} [Category.{v₁} D] {F : C ⥤ D}
    (hF : F.FullyFaithful) {X Y : C} (h : Retract (F.obj X) (F.obj Y)) : Retract X Y where
  i := hF.preimage h.i
  r := hF.preimage h.r
  retract := hF.map_injective <| by
    rw [F.map_comp, hF.map_preimage, hF.map_preimage, h.retract,
      Functor.map_id]

end CategoryTheory

namespace DCAG.AffineTilde

variable {R : CommRingCat.{u}}

/-- On a scheme a direct summand of a quasi-coherent module is quasi-coherent. -/
theorem isQuasicoherent_of_retract {X : Scheme.{u}} {F H : X.Modules}
    [H.IsQuasicoherent] (h : Retract F H) : F.IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso h.cokernelIso inferInstance

/-- A direct summand of `M^~`, for `M` finite projective, is `N^~` for a finite projective module
`N`. -/
theorem exists_finiteProjective_tilde_of_retract {M : ModuleCat.{u} R}
    [Module.Finite R M] [Module.Projective R M] {F H : (Spec R).Modules}
    (eH : (tilde.functor R).obj M ≅ H) (h : Retract F H) :
    ∃ N : ModuleCat.{u} R, Module.Finite R N ∧ Module.Projective R N ∧
      Nonempty ((tilde.functor R).obj N ≅ F) := by
  have : H.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso eH inferInstance
  obtain ⟨N, ⟨e⟩⟩ : (tilde.functor R).essImage F := by
    rw [essImage_tilde]
    exact isQuasicoherent_of_retract h
  have h' : Retract N M := tilde.fullyFaithfulFunctor.retract
    ((Retract.ofIso e).trans (h.trans (Retract.ofIso eH.symm)))
  have hsplit : h'.r.hom ∘ₗ h'.i.hom = LinearMap.id := by
    rw [← ModuleCat.hom_comp, h'.retract, ModuleCat.hom_id]
  have hsurj : Function.Surjective h'.r.hom := fun n ↦
    ⟨h'.i.hom n, by rw [← LinearMap.comp_apply, hsplit, LinearMap.id_apply]⟩
  exact ⟨N, Module.Finite.of_surjective h'.r.hom hsurj,
    Module.Projective.of_split h'.i.hom h'.r.hom hsplit, ⟨e⟩⟩

/-- The category of modules on a scheme has finite biproducts. -/
instance hasFiniteBiproducts_modules (X : Scheme.{u}) : HasFiniteBiproducts X.Modules :=
  HasFiniteBiproducts.of_hasFiniteProducts

variable (R) (n : ℕ)

/-- The sheaf `(R^n)^~` is the biproduct of `n` copies of `R^~`. -/
def tildeFinPi : (tilde.functor R).obj (ModuleCat.of R (Fin n → R)) ≅
    ⨁ fun _ : Fin n ↦ (tilde.functor R).obj (ModuleCat.of R R) :=
  (tilde.functor R).mapIso (ModuleCat.biproductIsoPi fun _ : Fin n ↦ ModuleCat.of R R).symm ≪≫
    (tilde.functor R).mapBiproduct _

/-- The finite free `𝒪_{Spec R}`-module of rank `n` is isomorphic to `(R^n)^~`. -/
def finiteFreeIsoTilde : StrictlyPerfect.finiteFree.{u} (Spec R).toRingedSpace n ≅
    (tilde.functor R).obj (ModuleCat.of R (Fin n → R)) :=
  (tildeFinPi R n).symm

variable {R n}

/-- A direct summand of a finite free `𝒪_{Spec R}`-module is `N^~` for a finite projective module
`N`. -/
theorem exists_finiteProjective_tilde_of_retract_finiteFree
    {F : StrictlyPerfect.OXMod.{u, u} (Spec R).toRingedSpace}
    (h : Retract F (StrictlyPerfect.finiteFree.{u} (Spec R).toRingedSpace n)) :
    ∃ N : ModuleCat.{u} R, Module.Finite R N ∧ Module.Projective R N ∧
      Nonempty ((tilde.functor R).obj N ≅ (F : (Spec R).Modules)) :=
  exists_finiteProjective_tilde_of_retract (M := ModuleCat.of R (Fin n → R))
    (finiteFreeIsoTilde R n).symm ⟨h.i, h.r, h.retract⟩

/-- For a finite projective module `N` the sheaf `N^~` is a direct summand of a finite free
`𝒪_{Spec R}`-module. -/
theorem isDirectSummandOfFiniteFree_tilde_of_projective (N : ModuleCat.{u} R)
    [Module.Finite R N] [Module.Projective R N] :
    StrictlyPerfect.IsDirectSummandOfFiniteFree (X := (Spec R).toRingedSpace)
      ((tilde.functor R).obj N) := by
  have hN : Module.Finite R N ∧ Module.Projective R N := ⟨‹_›, ‹_›⟩
  obtain ⟨n, f, g, hfg⟩ := ((Module.finite_projective_tfae R N).out 2 3).mp hN
  have h : Retract N (ModuleCat.of R (Fin n → R)) :=
    ⟨ModuleCat.ofHom g, ModuleCat.ofHom f, by ext x; exact LinearMap.congr_fun hfg x⟩
  have h' := (h.map (tilde.functor R)).trans (Retract.ofIso (finiteFreeIsoTilde R n).symm)
  exact (StrictlyPerfect.isDirectSummandOfFiniteFree_iff_retract _).mpr
    ⟨n, ⟨h'.i, h'.r, h'.retract⟩⟩

/-- The complex of `𝒪_{Spec R}`-modules of a bounded complex of finite projective `R`-modules is
strictly perfect. -/
theorem isStrictlyPerfect_tildeComplex_of_projective (E : CochainComplex (ModuleCat.{u} R) ℤ)
    (hbdd : {i : ℤ | ¬ IsZero (E.X i)}.Finite)
    (hfp : ∀ i : ℤ, Module.Finite R (E.X i) ∧ Module.Projective R (E.X i)) :
    StrictlyPerfect.IsStrictlyPerfect (X := (Spec R).toRingedSpace)
      (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj E) where
  bounded := hbdd.subset fun _ hi hz ↦ hi ((tilde.functor R).map_isZero hz)
  directSummand i :=
    have := (hfp i).1
    have := (hfp i).2
    isDirectSummandOfFiniteFree_tilde_of_projective (E.X i)

/-- The complex of `𝒪_{Spec R}`-modules of a bounded complex of finite free `R`-modules is strictly
perfect. -/
theorem isStrictlyPerfect_tildeComplex (E : CochainComplex (ModuleCat.{u} R) ℤ)
    (hbdd : {i : ℤ | ¬ IsZero (E.X i)}.Finite)
    (hff : ∀ i : ℤ, Module.Finite R (E.X i) ∧ Module.Free R (E.X i)) :
    StrictlyPerfect.IsStrictlyPerfect (X := (Spec R).toRingedSpace)
      (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj E) :=
  isStrictlyPerfect_tildeComplex_of_projective E hbdd fun i ↦
    have := (hff i).2
    ⟨(hff i).1, inferInstance⟩

end DCAG.AffineTilde
