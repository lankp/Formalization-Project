/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedHomTriangulated.lean and
DerivedHomSourceTriangulated.lean of the same folder
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomSourceCommShift
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplexFunctoriality
public import Preliminaries.CohomologyOnSites.InternalHom.TermwiseSplitShortExact
public import Preliminaries.DerivedCategories.DerivedCategory.DegreewiseSplitTriangle
public import Preliminaries.Tags.StacksAttribute

/-!
# The derived internal Hom is triangulated in its source

Let `(C, O)` be a ringed site and `M` an object of `D(O)`. The functor
`RSheafHom(-, M) : D(O)ᵒᵖ ⥤ D(O)` carries distinguished triangles to distinguished triangles.

Every distinguished triangle of `D(O)` comes from a short complex `S` of complexes that splits in
every degree, and `SheafHom(-, N)` carries the opposite of the triangle of `S` to the triangle of
`SheafHom(S, N)`.

## Main definitions

* `AlgebraicGeometry.RingedSite.mapTriangleOpTriangleOfDegreewiseSplitIso`: the isomorphism of these
  two triangles.

## Main results

* `AlgebraicGeometry.RingedSite.derivedSheafHomFlipIsTriangulated`: `RSheafHom(-, M)` is
  triangulated.
* `AlgebraicGeometry.RingedSite.exists_distinguished_derivedSheafHom`: the triangle of
  `RSheafHom(T, E)` for a distinguished triangle `T`.

## References

* [Stacks Project, Tag 08JC](https://stacks.math.columbia.edu/tag/08JC)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite
  CochainComplex CochainComplex.HomComplex DCAG.Homology.DegreewiseSplitTriangle
  DCAG.SheafOfModules.Tensor Opposite

universe u d

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, u, u})

section Complexes

variable (S : ShortComplex (CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ))
  (σ : ∀ n, (S.map (HomologicalComplex.eval _ _ n)).Splitting)
  (N : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)

/-- The restriction to `U` of the component `s ≫ d ≫ r` of the third morphism of the triangle. -/
private lemma over_s_comp_d_comp_r (U : X.C) (p : ℤ) :
    SheafOfModules.Hom.over ((σ (p + -1)).s ≫ S.X₂.d (p + -1) p ≫ (σ p).r) U =
      SheafOfModules.Hom.over (σ (p + -1)).s U ≫
        (restrictComplex X S.X₂ U).d (p + -1) p ≫ SheafOfModules.Hom.over (σ p).r U :=
  ((SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).map_comp _ _).trans
    (congrArg (_ ≫ ·) ((SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).map_comp _ _))

/-- `SheafHom(-, N)` carries the third morphism of the opposite of the triangle of `S` to that of
the triangle of `SheafHom(S, N)`, up to the shift of the source. -/
lemma homMap_shiftHomOfDegreewiseSplit :
    homMap X (shiftHomOfDegreewiseSplit S σ) (𝟙 N) =
      homOfDegreewiseSplit (internalHomShortComplex X S N) (internalHomTermwiseSplitting X S N σ) ≫
        (sheafHomSourceShiftIso X (K := S.X₃) (M := N) (-1) 1 (by lia)).hom := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ SheafHomComplex.hom_ext _ fun U s ↦ ?_
  have h : (homOfDegreewiseSplit (internalHomShortComplex X S N)
      (internalHomTermwiseSplitting X S N σ)).f n =
        homDegreeMap X (fun p ↦ (σ p).r) (fun q ↦ 𝟙 (N.X q)) n ≫
          (sheafHomComplex X S.X₂ N).obj.d n (n + 1) ≫
            homDegreeMap X (fun p ↦ (σ p).s) (fun q ↦ 𝟙 (N.X q)) (n + 1) :=
    homOfDegreewiseSplit_f _ _ _
  rw [HomologicalComplex.comp_f, homMap_f, h, sheafHomSourceShiftIso_hom_f,
    sectionsEquiv_homDegreeMap, comp_val_app_apply, comp_val_app_apply, comp_val_app_apply,
    sectionsEquiv_sourceShiftHom, sectionsEquiv_homDegreeMap, SheafHomComplex.sectionsEquiv_d,
    sectionsEquiv_homDegreeMap]
  refine Cochain.ext _ _ fun p q hpq ↦ ?_
  rw [cochainConj_v, cochainSourceShift_v, cochainConj_v,
    δ_v n (n + 1) rfl _ (p + -1) q (by lia) (q - 1) p (by lia) (by lia), cochainConj_v]
  have hsr : (show S.X₃.X (p + -1) ⟶ S.X₂.X (p + -1) from (σ (p + -1)).s).over U ≫
      (show S.X₂.X (p + -1) ⟶ S.X₁.X (p + -1) from (σ (p + -1)).r).over U = 0 :=
    over_hom_ext X fun _ _ x ↦
      congrArg (fun f : S.X₃.X (p + -1) ⟶ S.X₁.X (p + -1) ↦ f.val.app _ x) (σ (p + -1)).s_r
  have hsign : (-1 * n + -1 * (-1 - 1) / 2).negOnePow * (n + 1).negOnePow = 1 := by
    rw [← Int.negOnePow_add, show -1 * n + -1 * (-1 - 1) / 2 + (n + 1) = 2 by lia]
    exact Int.negOnePow_even 2 even_two
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, Linear.units_smul_comp,
    Linear.comp_units_smul, reassoc_of% hsr, Limits.zero_comp, zero_add, smul_smul, hsign, one_smul,
    cochainConj_v]
  have hid : SheafOfModules.Hom.over (𝟙 (N.X q)) U = 𝟙 _ :=
    (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).map_id _
  rw [shiftHomOfDegreewiseSplit_f, HomologicalComplex.id_f, hid, over_s_comp_d_comp_r,
    Category.assoc, Category.assoc]
  exact congrArg (_ ≫ _ ≫ _ ≫ _ ≫ ·) (Category.comp_id _).symm

/-- `SheafHom(-, N)` carries the opposite of the triangle of `S` to the triangle of
`SheafHom(S, N)`. -/
def mapTriangleOpTriangleOfDegreewiseSplitIso :
    ((sheafHomComplexBifunctor X).flip.obj N).mapTriangle.obj
        ((triangleOpEquivalence _).functor.obj (op (triangleOfDegreewiseSplit S σ))) ≅
      triangleOfDegreewiseSplit (internalHomShortComplex X S N)
        (internalHomTermwiseSplitting X S N σ) :=
  Triangle.isoMk _ _ (Iso.refl (sheafHomComplex X S.X₃ N).obj)
    (Iso.refl (sheafHomComplex X S.X₂ N).obj) (Iso.refl (sheafHomComplex X S.X₁ N).obj)
    ((Category.comp_id (homMap X S.g (𝟙 N))).trans (Category.id_comp _).symm)
    ((Category.comp_id (homMap X S.f (𝟙 N))).trans (Category.id_comp _).symm) <| by
      refine (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans <|
        (Category.comp_id _).trans <| Eq.trans ?_ (Category.id_comp _).symm
      refine (Iso.comp_inv_eq (sheafHomSourceShiftIso X (K := S.X₃) (M := N) (-1) 1 (by lia))).2 ?_
      exact (congrArg (homMap X · (𝟙 N))
        (opTriangle_triangleOfDegreewiseSplit_mor₃_unop S σ)).trans
          (homMap_shiftHomOfDegreewiseSplit X S σ N)

end Complexes

section Derived

open DerivedCategory

variable [HasDerivedCategory.{d} (SheafOfModules.{u} (ringSheaf X.O))]

attribute [local instance] derivedSheafHomFlipLifting derivedSheafHomModelFlipCommShift
  derivedSheafHomFlipCommShiftOfQ

/-- `RSheafHom(-, N)` is triangulated for a complex `N`. -/
private theorem isTriangulated_derivedSheafHomFlip_of_Q
    (N : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) :
    ((derivedSheafHomBifunctor X).flip.obj (Q.obj N)).IsTriangulated := by
  refine ⟨fun T hT ↦ ?_⟩
  obtain ⟨T₀, hT₀, ⟨eT⟩⟩ := (mem_distTriang_op_iff' T).1 hT
  obtain ⟨S, σ, ⟨e₀⟩⟩ := exists_iso_Q_mapTriangle_triangleOfDegreewiseSplit T₀ hT₀
  refine isomorphic_distinguished _
    (Q_mapTriangle_triangleOfDegreewiseSplit_distinguished
      (internalHomShortComplex X S ((kInjectiveResolution X).obj N))
      (internalHomTermwiseSplitting X S ((kInjectiveResolution X).obj N) σ)) _ ?_
  have := Functor.CommShift.ofIso_compatibility (derivedSheafHomModelFlipIso X N) ℤ
  exact ((derivedSheafHomBifunctor X).flip.obj (Q.obj N)).mapTriangle.mapIso
      (eT ≪≫ (triangleOpEquivalence _).functor.mapIso (Iso.op e₀.symm) ≪≫
        DCAG.CategoryTheory.OppositeShift.opTriangleMapTriangleIso Q
          (triangleOfDegreewiseSplit S σ)) ≪≫
    ((Functor.mapTriangleCompIso Q.op
        ((derivedSheafHomBifunctor X).flip.obj (Q.obj N))).app _).symm ≪≫
    (Functor.mapTriangleIso (Localization.Lifting.iso Q.op
        (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)).op
        ((derivedSheafHomModel X).flip.obj N)
        ((derivedSheafHomBifunctor X).flip.obj (Q.obj N)))).app _ ≪≫
    (Functor.mapTriangleIso (derivedSheafHomModelFlipIso X N)).symm.app _ ≪≫
    (Functor.mapTriangleCompIso
      ((sheafHomComplexBifunctor X).flip.obj ((kInjectiveResolution X).obj N)) Q).app _ ≪≫
    Q.mapTriangle.mapIso
      (mapTriangleOpTriangleOfDegreewiseSplitIso X S σ ((kInjectiveResolution X).obj N))

/-- `RSheafHom(-, M)` carries distinguished triangles to distinguished triangles. -/
instance derivedSheafHomFlipIsTriangulated
    (M : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    ((derivedSheafHomBifunctor X).flip.obj M).IsTriangulated := by
  let e := (derivedSheafHomBifunctor X).flip.mapIso (Q.objObjPreimageIso M)
  have := isTriangulated_derivedSheafHomFlip_of_Q X (Q.objPreimage M)
  have := Functor.CommShift.ofIso_compatibility e ℤ
  exact Functor.isTriangulated_of_iso e

/-- Let `T` be a distinguished triangle of `D(O)` and `E` an object. The morphisms
`RSheafHom(T.obj₃, E) ⟶ RSheafHom(T.obj₂, E) ⟶ RSheafHom(T.obj₁, E)` are the first two morphisms of
a distinguished triangle. -/
@[stacks 08JC "contravariant variable"]
theorem exists_distinguished_derivedSheafHom
    (E : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)))
    (T : Triangle (DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))))
    (hT : T ∈ distTriang (DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)))) :
    ∃ δ : ((derivedSheafHomBifunctor X).flip.obj E).obj (op T.obj₁) ⟶
        (((derivedSheafHomBifunctor X).flip.obj E).obj (op T.obj₃))⟦(1 : ℤ)⟧,
      Triangle.mk
        (((derivedSheafHomBifunctor X).flip.obj E).map T.mor₂.op)
        (((derivedSheafHomBifunctor X).flip.obj E).map T.mor₁.op)
        δ ∈ distTriang (DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :=
  ⟨_, ((derivedSheafHomBifunctor X).flip.obj E).map_distinguished _ (op_distinguished T hT)⟩

end Derived

variable [HasDerivedCategory.{d} (SheafOfModules.{u} (ringSheaf X.O))]

/-- The comparison of `RSheafHom(K, M)`, for `M` K-injective, with the complex `SheafHom(K, M)` is
natural in `K`. -/
theorem derivedSheafHomComparison_naturality_id
    {K K' M : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    [M.IsKInjective]
    (f : K' ⟶ K) :
    ((derivedSheafHomBifunctor X).map (DerivedCategory.Q.map f).op).app
        (DerivedCategory.Q.obj M) ≫ (derivedSheafHomComparison X K' M).hom =
      (derivedSheafHomComparison X K M).hom ≫
        DerivedCategory.Q.map (AlgebraicGeometry.RingedSite.homMap X f (𝟙 M)) := by
  have h := derivedSheafHomComparison_naturality X f (𝟙 M)
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact h

end AlgebraicGeometry.RingedSite

end
