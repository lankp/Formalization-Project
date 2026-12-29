/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/RingCohomologyMapMate.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RingCohomologyMapLocal
public import Preliminaries.Categories.Adjunction.BaseChangeSquareTransport
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnit

/-!
# The comparison of Stacks 065Z as a base change map

For a commutative square of commutative rings `f : R → A`, `g : R → R'`, `h : A → A'`,
`i : R' → A'` with common composite `c : R → A'`, derived extension of scalars along the four
edges and derived restriction of scalars along `f` and `i` form a square of adjunctions, with the
two composites identified with derived extension of scalars along `c` by the composition
isomorphisms. The comparison `K|_R ⊗ᴸ_R R' ⟶ (K ⊗ᴸ_A A')|_{R'}` of Stacks 065Z is its base change
map `DCAG.CategoryTheory.BaseChange.map`.

## Main definitions

* `RingTheory.TorIndependence.totalDerivedExtensionScalarsCompOfEq`: the composition isomorphism
  `D_f ⋙ D_h ≅ D_c` of the chosen models, for `h ∘ f = c`.

## Main results

* `RingTheory.TorIndependence.ringHomSquareComparison_app_eq_map`
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace RingTheory.TorIndependence

attribute [local instance] HasDerivedCategory.standard

section RingHom

variable {R A R' A' : Type u} [CommRing R] [CommRing A] [CommRing R'] [CommRing A']

/-- The composition isomorphism `D_f ⋙ D_h ≅ D_c` of the chosen models of derived extension of
scalars, along an equality `h ∘ f = c` of ring homomorphisms. -/
abbrev totalDerivedExtensionScalarsCompOfEq (f : R →+* A) (h : A →+* A') (c : R →+* A')
    (hc : h.comp f = c) :
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} f).functor ⋙
        (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
          h).functor ≅
      (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} c).functor :=
  DCAG.DerivedExtensionScalarsModelComp.compModelIso.{u, u, u, u, u + 1, u + 1, u + 1} f h
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} f).functor
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} f).comparison
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} h).functor
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} h).comparison
    c hc

/-- The composition isomorphism of the chosen models, read against the comparisons: it is induced
by the degreewise composition isomorphism of extension of scalars, cast along `h ∘ f = c`. -/
theorem totalDerivedExtensionScalarsCompOfEq_hom_app_comparison (f : R →+* A) (h : A →+* A')
    (c : R →+* A') (hc : h.comp f = c) (P : CochainComplex (ModuleCat.{u} R) ℤ) :
    (totalDerivedExtensionScalarsCompOfEq f h c hc).hom.app (DerivedCategory.Q.obj P) ≫
        (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
          c).comparison.app P =
      (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
          h).functor.map
          ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
            f).comparison.app P) ≫
        (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
          h).comparison.app
          (((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj P) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
          (extendScalarsCompInvOfEq.{u, u, u, u} f h c hc) (ComplexShape.up ℤ)).app P) :=
  (DCAG.DerivedExtensionScalarsModelComp.compModelIso_hom_app_comp_comparison.{u, u, u,
    u, u + 1, u + 1, u + 1} f h _ _ _ _ c hc P).trans
    (DCAG.DerivedExtensionScalarsModelComp.compComparisonOfEq_app_eq.{u, u, u, u} f h _ _ _ _
      c hc P)

/-- **The comparison of Stacks 065Z is the base change map** of the square of derived
extension/restriction adjunctions along `f` and `i`, with the composites identified with derived
extension of scalars along `c` by the composition isomorphisms. -/
theorem ringHomSquareComparison_app_eq_map (f : R →+* A) (g : R →+* R') (h : A →+* A')
    (i : R' →+* A') (c : R →+* A') (h1 : h.comp f = c) (h2 : i.comp g = c)
    (K : DerivedCategory (ModuleCat.{u} A)) :
    (ringHomSquareComparison f g h i (h1.trans h2.symm)).app K =
      DCAG.CategoryTheory.BaseChange.map (totalDerivedExtensionScalarsAdjunction f)
        (totalDerivedExtensionScalarsAdjunction i) (totalDerivedExtensionScalarsCompOfEq g i c h2)
        (totalDerivedExtensionScalarsCompOfEq f h c h1) K := by
  let Tf := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} f
  let Tg := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} g
  let Th := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} h
  let Ti := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} i
  let Tc := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} c
  let adjf := totalDerivedExtensionScalarsAdjunction f
  let adji := totalDerivedExtensionScalarsAdjunction i
  let eg := totalDerivedExtensionScalarsCompOfEq g i c h2
  let ef := totalDerivedExtensionScalarsCompOfEq f h c h1
  let τ := ringHomSquareComparison f g h i (h1.trans h2.symm)
  let Ri := (ModuleCat.restrictScalars.{u} i).mapDerivedCategory
  have : (ModuleCat.extendScalars.{u, u, u} g).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj.{u} g).isLeftAdjoint
  have : (ModuleCat.extendScalars.{u, u, u} h).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj.{u} h).isLeftAdjoint
  have := Tf.isLeftDerived
  have := Tg.isLeftDerived
  have := Th.isLeftDerived
  have := Ti.isLeftDerived
  -- the 2-cell of the comparison: the mate of `τ`
  have hτ : mateEquiv adjf adji ((mateEquiv adjf adji).symm τ) = τ := Equiv.apply_symm_apply _ _
  let α : Tg.functor ⋙ Ti.functor ⟶ Tf.functor ⋙ Th.functor :=
    (mateEquiv adjf adji).symm τ
  have hM : ∀ N, Tg.functor.map (adjf.unit.app N) ≫ τ.app (Tf.functor.obj N) =
      adji.unit.app (Tg.functor.obj N) ≫ Ri.map (α.app N) := fun N => by
    have := unit_mateEquiv adjf adji ((mateEquiv adjf adji).symm τ) N
    rwa [hτ] at this
  have hα : α = eg.hom ≫ ef.inv := by
    refine Localization.natTrans_ext DerivedCategory.Q
      (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)) fun X => ?_
    obtain ⟨P, p, hP, _, hp, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u, u} X
    have : IsIso (DerivedCategory.Q.map p) := Localization.inverts DerivedCategory.Q
      (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)) p hp
    rw [← cancel_epi ((Tg.functor ⋙ Ti.functor).map (DerivedCategory.Q.map p)), α.naturality,
      (eg.hom ≫ ef.inv).naturality]
    refine congrArg (· ≫ _) ?_
    let QP := DerivedCategory.Q.obj P
    let ccg := DCAG.DerivedExtensionScalarsModelComp.compComparisonOfEq.{u, u, u, u}
      g i Tg.functor Tg.comparison Ti.functor Ti.comparison c h2
    let ccf := DCAG.DerivedExtensionScalarsModelComp.compComparisonOfEq.{u, u, u, u}
      f h Tf.functor Tf.comparison Th.functor Th.comparison c h1
    have hU : adji.unit.app (Tg.functor.obj QP) ≫ Ri.map (ccg.app P) =
        Tg.functor.map (adjf.unit.app QP) ≫ τ.app (Tf.functor.obj QP) ≫ Ri.map (ccf.app P) :=
      @unit_comp_compComparisonOfEq.{u, u, u, u} R A R' A' _ _ _ _ _ _ _ _ f g h i _ _ c h1 h2
        Tg.functor Th.functor Tg.comparison Th.comparison Tg.isLeftDerived Th.isLeftDerived
        Tf.functor Tf.comparison Ti.functor Ti.comparison Tf.isLeftDerived Ti.isLeftDerived P
    have h3 : ccg.app P = α.app QP ≫ ccf.app P := by
      apply (adji.homEquiv _ _).injective
      rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Ri.map_comp, hU,
        reassoc_of% hM QP]
    have hg : eg.hom.app QP ≫ Tc.comparison.app P = ccg.app P :=
      DCAG.DerivedExtensionScalarsModelComp.compModelIso_hom_app_comp_comparison.{u, u, u,
        u, u + 1, u + 1, u + 1} g i Tg.functor Tg.comparison Ti.functor Ti.comparison c h2 P
    have hf : ef.hom.app QP ≫ Tc.comparison.app P = ccf.app P :=
      DCAG.DerivedExtensionScalarsModelComp.compModelIso_hom_app_comp_comparison.{u, u, u,
        u, u + 1, u + 1, u + 1} f h Tf.functor Tf.comparison Th.functor Th.comparison c h1 P
    have : IsIso (Tc.comparison.app P) := Tc.comparison_isIso_of_kFlat P hP
    rw [← cancel_mono (ef.hom.app QP ≫ Tc.comparison.app P), hf, ← h3, ← hg]
    simp only [NatTrans.comp_app, Category.assoc]
    rw [← hf, Iso.inv_hom_id_app_assoc]
  refine DCAG.CategoryTheory.BaseChange.app_eq_map_of_unit adjf adji eg ef τ (fun N => ?_) K
  rw [hM N, hα]
  rfl

end RingHom

end RingTheory.TorIndependence

end
