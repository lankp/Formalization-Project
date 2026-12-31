/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RegularImmersion/ConormalLocallyFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.ModuleLimits.MapDescent
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.QuasiRegular.SpanIdeal
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Restriction
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.RingedSpaceComorphism
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.ConstructionsOfSchemes.FiniteLocallyFree.Pullback
public import SchemeTheory.Divisors.ConormalAlgebra.ReesPullback
public import SchemeTheory.Divisors.Descent.LocalOnTarget.RegularImmersion
public import SchemeTheory.Divisors.FlatBaseChange
public import SchemeTheory.Divisors.KoszulRegularIdealSheaf.Algebra
public import SchemeTheory.LimitsOfSchemes.AffineTilde
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Relative
public import SchemeTheory.LimitsOfSchemes.IndexHomUniverse
public import SchemeTheory.MorphismsOfSchemes.Closure.ImmersionImage
public import SchemeTheory.MorphismsOfSchemes.ConormalAlgebra.Factorization
public import SchemeTheory.MorphismsOfSchemes.Thickenings.ConormalSheaf
public import SchemeTheory.Schemes.QuasiCoherent.AffineLocalFree
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The conormal sheaf of a quasi-regular immersion

A quasi-coherent module on a scheme is finite locally free if every point has an affine neighborhood
over which its sections form a finite locally free module. This holds for the conormal sheaf of a
quasi-regular immersion.

## Main results

* `DCAG.Modules.isFiniteLocallyFree_of_module_affineOpens`
* `isFiniteLocallyFree_conormalSheaf_of_isQuasiRegularImmersion`

## References

* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
* [Stacks Project, Tag 05JM](https://stacks.math.columbia.edu/tag/05JM)
* [Stacks Project, Tag 063M](https://stacks.math.columbia.edu/tag/063M)
* [Stacks Project, Tag 063G](https://stacks.math.columbia.edu/tag/063G)
* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
* [Stacks Project, Tag 08RK](https://stacks.math.columbia.edu/tag/08RK)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules (restrictFunctor restrictFunctorComp restrictFunctorCongr
  restrictFunctorId)

universe u

/-- Let `φ : N ≃ N'` be an isomorphism of modules over an isomorphism of rings. If `N` is finite and
projective, then so is `N'`. -/
theorem finite_projective_of_ringEquiv {A B : Type u} [CommRing A] [CommRing B] (σ : A ≃+* B)
    {N : Type u} [AddCommGroup N] [Module A N] {N' : Type u} [AddCommGroup N'] [Module B N']
    (φ : N ≃+ N') (hφ : ∀ (a : A) (x : N), φ (a • x) = σ a • φ x)
    (hfin : Module.Finite A N) (hproj : Module.Projective A N) :
    Module.Finite B N' ∧ Module.Projective B N' := by
  have _ := hproj
  have _ := RingHomInvPair.of_ringEquiv σ
  have _ := RingHomInvPair.of_ringEquiv_symm σ
  obtain ⟨s, hsfin, hs⟩ := Submodule.fg_def.mp hfin.1
  refine ⟨⟨?_⟩, Module.Projective.of_equiv (σ := (σ : A →+* B)) (σ' := (σ.symm : B →+* A))
    { toFun := φ, invFun := φ.symm, map_add' := φ.map_add, map_smul' := hφ,
      left_inv := φ.left_inv, right_inv := φ.right_inv }⟩
  have key : ∀ x ∈ Submodule.span A s, φ x ∈ Submodule.span B (φ '' s) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [hφ]; exact Submodule.smul_mem _ _ hx
  rw [Submodule.fg_def]
  refine ⟨φ '' s, hsfin.image _, le_antisymm le_top fun y _ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := φ.surjective y
  exact key x (by rw [hs]; trivial)

namespace DCAG.Modules

variable {X : Scheme.{u}}

/-! ### Finite locally free modules on affine opens -/

/-- Let `g` be an open immersion. If the restriction of `F` along `g` is finite locally free, then
`F` is free of finite rank near every point of the image of `g`. -/
theorem exists_restrict_iso_free_of_isOpenImmersion' {Y : Scheme.{u}} (g : Y ⟶ X)
    [IsOpenImmersion g] (F : X.Modules) (y : Y)
    (h : Scheme.Modules.IsFiniteLocallyFree (F.restrict g)) :
    ∃ (U : X.Opens) (_ : g.base y ∈ U) (I : Type u) (_ : Finite I),
      Nonempty (F.restrict U.ι ≅ SheafOfModules.free.{u} I) := by
  obtain ⟨W, hW, I, hI, ⟨e⟩⟩ := h y
  let e₀ := g.isoImage W
  let iso₂ : restrictFunctor e₀.hom ⋙ restrictFunctor e₀.inv ≅ 𝟭 _ :=
    (restrictFunctorComp e₀.inv e₀.hom).symm ≪≫
      restrictFunctorCongr e₀.inv_hom_id ≪≫ restrictFunctorId
  refine ⟨g ''ᵁ W, ⟨y, hW, rfl⟩, I, hI, ⟨?_⟩⟩
  exact (iso₂.app (F.restrict (g ''ᵁ W).ι)).symm ≪≫
    (restrictFunctor e₀.inv).mapIso ((restrictImageIso g W F).symm ≪≫ e) ≪≫
    (freeRestrictIso e₀.inv I).symm

/-- If the sections of a quasi-coherent module `F` over an affine open `U` form a finite locally
free module, then the restriction of `F` to `U` is finite locally free. -/
theorem isFiniteLocallyFree_restrict_fromSpec (F : X.Modules) [F.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) (h : Module.IsFiniteLocallyFree Γ(X, U) Γ(F, U)) :
    Scheme.Modules.IsFiniteLocallyFree (F.restrict hU.fromSpec) :=
  Scheme.Modules.IsFiniteLocallyFree.of_iso (tildeIsoRestrictFromSpec F hU)
    ((AlgebraicGeometry.isFiniteLocallyFree_tilde_iff Γ(X, U) Γ(F, U)).mpr h)

/-- A quasi-coherent module is finite locally free if every point has an affine neighborhood over
which its sections form a finite locally free module. -/
theorem isFiniteLocallyFree_of_module_affineOpens (F : X.Modules) [F.IsQuasicoherent]
    (h : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      Module.IsFiniteLocallyFree Γ(X, U.1) Γ(F, U.1)) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} F := by
  refine (Scheme.Modules.isFiniteLocallyFree_iff F).mp fun x ↦ ?_
  obtain ⟨U, hxU, hmod⟩ := h x
  have hU : IsAffineOpen U.1 := U.2
  have hx : x ∈ Set.range hU.fromSpec.base := by
    rw [← Scheme.Hom.coe_opensRange, hU.opensRange_fromSpec]
    exact hxU
  obtain ⟨y, hy⟩ := hx
  obtain ⟨V, hxV, I, hI, hfree⟩ := exists_restrict_iso_free_of_isOpenImmersion' hU.fromSpec F y
    (isFiniteLocallyFree_restrict_fromSpec F hU hmod)
  exact ⟨V, hy ▸ hxV, I, hI, hfree⟩

end DCAG.Modules

namespace DCAG.AlgebraicGeometry.RegularIdealSheaf

/-! ### The conormal sheaf -/

variable {Z X : Scheme.{u}}

/-- Let `i : Z ⟶ X` be a quasi-regular immersion. Every point of `Z` has an affine neighborhood over
which the sections of the conormal sheaf form a finite locally free module. -/
@[ega "IV 19.1.3" "partial", sga "3 III 4.22" "partial", sga "3 III 4.6.2" "partial"]
theorem exists_affineOpen_isFiniteLocallyFree_sections_conormalSheaf (i : Z ⟶ X) [IsImmersion i]
    (h : IsQuasiRegularImmersion i) (C : Z.Modules)
    (hC : C = DCAG.Conormal.conormalSheaf i) (z : Z) :
    ∃ U : Z.affineOpens, z ∈ U.1 ∧ Module.IsFiniteLocallyFree Γ(Z, U.1) Γ(C, U.1) := by
  have hgen := (_root_.AlgebraicGeometry.isQuasiRegularIdealSheaf_iff_kerGeneratedBy
    i.liftCoborder).mp h
  obtain ⟨V, hzV, r, f, hspan, hqseq⟩ := hgen (i.liftCoborder.base z) (subset_closure ⟨z, rfl⟩)
  obtain ⟨I, e, he⟩ := DCAG.Conormal.exists_affineModel i.liftCoborder V.1 V.2
  have hI : RingHom.ker (i.liftCoborder.app V.1).hom = I := by
    have hk := DCAG.Conormal.ker_appLE_eq_of_affineModel i.liftCoborder V.1 V.2 I e he
    rwa [Scheme.Hom.appLE_eq_app] at hk
  subst hI
  have hsurj : Function.Surjective (i.liftCoborder.app V.1).hom :=
    i.liftCoborder.app_surjective V.1 V.2
  obtain ⟨hfin, hproj⟩ := Quasiregular.cotangent_finite_projective_of_quasiregular _
    (hspan ▸ Quasiregular.isQuasiregularIdeal_span_range f hqseq)
  have hc : (ModuleCat.restrictScalars (i.liftCoborder.app V.1).hom).obj
      (ModuleCat.of Γ(Z, i.liftCoborder ⁻¹ᵁ V.1) Γ(C, i.liftCoborder ⁻¹ᵁ V.1)) ≅
        ModuleCat.of Γ(i.coborderRange.toScheme, V.1)
          (RingHom.ker (i.liftCoborder.app V.1).hom).Cotangent := by
    subst hC
    exact DCAG.Conormal.pushforwardConormalIsoCotangent i i.coborderRange i.liftCoborder
      i.liftCoborder_ι V.1 V.2 _ e he
  refine ⟨⟨i.liftCoborder ⁻¹ᵁ V.1,
    DCAG.Conormal.isAffineOpen_preimage_of_affineModel i.liftCoborder V.1 _ e⟩, hzV, ?_⟩
  refine (Module.isFiniteLocallyFree_iff_finite_projective _ _).mpr
    (finite_projective_of_ringEquiv
      (RingHom.quotientKerEquivOfSurjective hsurj) hc.toLinearEquiv.symm.toAddEquiv ?_ hfin hproj)
  intro a x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact (congrArg hc.toLinearEquiv.symm (IsScalarTower.algebraMap_smul _ a x)).trans
    (hc.toLinearEquiv.symm.map_smul a x)

/-- The conormal sheaf of a quasi-regular immersion is finite locally free. -/
@[ega "IV 19.1.3",
  sga "3 III 4.22" "partial",
  sga "3 III 4.6.2" "more general",
  sga "6 VII 1.6" "more general",
  sga "6 X 7.1" "more general"]
theorem isFiniteLocallyFree_conormalSheaf_of_isQuasiRegularImmersion (i : Z ⟶ X) [IsImmersion i]
    (h : IsQuasiRegularImmersion i) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      (DCAG.Conormal.conormalSheaf i) := by
  obtain ⟨C, hC⟩ : ∃ C : Z.Modules, C = DCAG.Conormal.conormalSheaf i := ⟨_, rfl⟩
  have hqc : C.IsQuasicoherent := by
    subst hC
    exact DCAG.Conormal.conormalSheaf_isQuasicoherent i
  have key := DCAG.Modules.isFiniteLocallyFree_of_module_affineOpens C
    fun z ↦ exists_affineOpen_isFiniteLocallyFree_sections_conormalSheaf i h C hC z
  rwa [hC] at key

end DCAG.AlgebraicGeometry.RegularIdealSheaf

end
