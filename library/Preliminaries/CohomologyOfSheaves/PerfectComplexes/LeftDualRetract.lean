/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/LeftDualRetract.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.LeftDualLocalCoevaluation
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.RestrictDerivedMonoidal
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.UnitComplexMaps
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.DerivedTensorIsoNaturality

/-!
# Retracts from a factorization of the coevaluation

Let `M ⊣ N` be an exact pairing in `D(O_X)`, with `M` and `N` represented by K-flat complexes `M^•`
and `N^•`. If over an open `W` the coevaluation is given by a cocycle that comes from a complex over
`K ⊗ N^•`, for a morphism `K ⟶ M^•`, then `M|_W` is a retract of `K|_W`.

## Main results

* `CategoryTheory.nonempty_retract_map_of_factorization`: the statement for a monoidal functor.
* `DCAG.Cohomology.LeftDualPerfect.exists_local_cocycle_data`: a morphism of `D(O_X)` out of
  `O_X[0]` is locally given by a cocycle.
* `DCAG.Cohomology.LeftDualPerfect.nonempty_retract_restrict`: the statement over an open.

## References

* [Stacks Project, Tag 0FPD](https://stacks.math.columbia.edu/tag/0FPD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open TopologicalSpace Opposite DCAG.SheafOfModules.DerivedMonoidal
open DCAG.Cohomology.MonoidalDerived

universe w₁ w₂ v₁ v₂ u₁ u₂ u d d'

/-- Let `R : A ⥤ B` be an exact functor of abelian categories and let `α = Q(γ) ≫ Q(f)⁻¹` with a
quasi-isomorphism `f`. If `β` is a morphism of complexes with `Q(β ≫ R(f)) = Q(R(γ))`, then `R(α)`
corresponds to `Q(β)` under the isomorphisms `R(Q(-)) ≅ Q(R(-))`. -/
theorem _root_.CategoryTheory.Functor.mapDerivedCategory_map_eq_of_Q_eq {A : Type u₁}
    [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A] {B : Type u₂} [Category.{v₂} B]
    [Abelian B] [HasDerivedCategory.{w₂} B] (R : A ⥤ B) [R.Additive] [PreservesFiniteLimits R]
    [PreservesFiniteColimits R] {E F G : CochainComplex A ℤ}
    (α : DerivedCategory.Q.obj E ⟶ DerivedCategory.Q.obj F) (γ : E ⟶ G) (f : F ⟶ G)
    (hf : IsIso (DerivedCategory.Q.map f))
    (hαfac : α = DerivedCategory.Q.map γ ≫ CategoryTheory.inv (DerivedCategory.Q.map f))
    (β : (R.mapHomologicalComplex (ComplexShape.up ℤ)).obj E ⟶
      (R.mapHomologicalComplex (ComplexShape.up ℤ)).obj F)
    (hβ : DerivedCategory.Q.map (β ≫ (R.mapHomologicalComplex (ComplexShape.up ℤ)).map f) =
      DerivedCategory.Q.map ((R.mapHomologicalComplex (ComplexShape.up ℤ)).map γ)) :
    R.mapDerivedCategory.map α ≫ R.mapDerivedCategoryFactors.hom.app F =
      R.mapDerivedCategoryFactors.hom.app E ≫ DerivedCategory.Q.map β := by
  have hfq : QuasiIso f := (DerivedCategory.isIso_Q_map_iff_quasiIso (C := A) f).mp hf
  have : IsIso (DerivedCategory.Q.map ((R.mapHomologicalComplex (ComplexShape.up ℤ)).map f)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (C := B) _).2 inferInstance
  have h : α ≫ DerivedCategory.Q.map f = DerivedCategory.Q.map γ := by
    rw [hαfac, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [← cancel_mono (DerivedCategory.Q.map
      ((R.mapHomologicalComplex (ComplexShape.up ℤ)).map f)), Category.assoc, Category.assoc,
    ← CategoryTheory.Functor.map_comp, hβ, ← R.mapDerivedCategoryFactors_hom_naturality f,
    ← R.mapDerivedCategoryFactors_hom_naturality γ, ← h, CategoryTheory.Functor.map_comp,
    Category.assoc]

namespace CategoryTheory

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- Let `M ⊣ N` be an exact pairing in `C` and `F : C ⥤ D` a monoidal functor. Let `𝟙 ≅ U₀`,
`M' ≅ M`, `N' ≅ N` and `M' ⊗ N' ≅ T`, and let `s : S ⟶ T` correspond to `j' ▷ N'` under
`S ≅ K' ⊗ N'`. If the image under `F` of the coevaluation factors through the image of `s`, then
`F M` is a retract of `F K'`. -/
theorem nonempty_retract_map_of_factorization {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
    (M N : C) [ExactPairing M N] {U₀ M' N' T K' S : C} (u : 𝟙_ C ≅ U₀) (eM : M' ≅ M)
    (eN : N' ≅ N) (comp : M' ⊗ N' ≅ T) (j' : K' ⟶ M') (s : S ⟶ T) (Θ : S ≅ K' ⊗ N')
    (hΘ : Θ.hom ≫ (j' ▷ N') = s ≫ comp.inv)
    {U₁ S' T' : D} (φU : F.obj U₀ ≅ U₁) (φS : F.obj S ≅ S') (φT : F.obj T ≅ T') (s' : S' ⟶ T')
    (hs : F.map s ≫ φT.hom = φS.hom ≫ s') (b : U₁ ⟶ S')
    (hβ : F.map (u.inv ≫ (η_ M N ≫ (eM.inv ⊗ₘ eN.inv)) ≫ comp.hom) ≫ φT.hom = φU.hom ≫ b ≫ s') :
    Nonempty (@Retract D _ (F.obj M) (F.obj K')) := by
  let := ExactPairing.map F M N
  obtain ⟨c, hc⟩ : ∃ c, c = u.inv ≫ (η_ M N ≫ (eM.inv ⊗ₘ eN.inv)) ≫ comp.hom := ⟨_, rfl⟩
  rw [← hc] at hβ
  have hη : η_ M N = u.hom ≫ c ≫ comp.inv ≫ (eM.hom ⊗ₘ eN.hom) := by
    simp [hc]
  have hs' : φS.inv ≫ F.map s = s' ≫ φT.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hs, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hF : F.map c = φU.hom ≫ b ≫ φS.inv ≫ F.map s := by
    rw [(Iso.eq_comp_inv _).mpr hβ, Category.assoc, Category.assoc, ← hs']
  have E2 : s ≫ comp.inv ≫ (eM.hom ⊗ₘ eN.hom) =
      Θ.hom ≫ (K' ◁ eN.hom) ≫ ((j' ≫ eM.hom) ▷ N) := by
    rw [whisker_exchange, MonoidalCategory.tensorHom_def, ← Category.assoc s, ← hΘ]
    simp only [Category.assoc, comp_whiskerRight]
  have E4 : F.map s ≫ F.map comp.inv ≫ F.map (eM.hom ⊗ₘ eN.hom) =
      F.map Θ.hom ≫ F.map (K' ◁ eN.hom) ≫ F.map (j' ▷ N) ≫ F.map (eM.hom ▷ N) := by
    simpa only [Functor.map_comp, Category.assoc, comp_whiskerRight] using congrArg F.map E2
  refine ⟨ExactPairing.retractOfCoevaluationFactors (F.map (j' ≫ eM.hom))
    (ε F ≫ F.map u.hom ≫ φU.hom ≫ b ≫ φS.inv ≫ F.map Θ.hom ≫ F.map (K' ◁ eN.hom) ≫
      δ F K' N) ?_⟩
  rw [ExactPairing.map_coevaluation, hη]
  simp only [Functor.map_comp, Category.assoc, hF, comp_whiskerRight, δ_natural_left_assoc,
    δ_natural_left]
  rw [reassoc_of% E4]

end CategoryTheory

namespace DCAG.Cohomology.LeftDualPerfect

variable (X : RingedSpace.{u, u})

/-- The open `W` as the image of the whole of `X|_W`. It is reducible since it only abbreviates the
image. -/
abbrev topOpen (W : Opens X) : Opens X := W.isOpenEmbedding.functor.obj ⊤

/-- The open `topOpen X W` is `W`. -/
theorem topOpen_eq (W : Opens X) : topOpen X W = W := by simp

/-- The complex `O_X[0]` restricts to `O_{X|_W}[0]`. -/
def restrictUnitComplexIso (W : Opens X) :
    ((restrictMod X W).mapHomologicalComplex (ComplexShape.up ℤ)).obj (unitComplexR X.sheaf) ≅
      unitComplexR (X.restrict W.isOpenEmbedding).sheaf :=
  (HomologicalComplex.singleMapHomologicalComplex (restrictMod X W) (ComplexShape.up ℤ) 0).app _

/-- The cocycle of the restriction to `W` of a morphism `γ` out of `O_X[0]` is the restriction of
the cocycle of `γ`. -/
theorem cocycleOf_restrict (W : Opens X) {G : Complexes X.sheaf}
    (γ : unitComplexR X.sheaf ⟶ G) :
    cocycleOf ((restrictUnitComplexIso X W).inv ≫
        ((restrictMod X W).mapHomologicalComplex (ComplexShape.up ℤ)).map γ) =
      (G.X 0).val.map (homOfLE le_top : topOpen X W ⟶ ⊤).op (cocycleOf γ) :=
  (congrArg (fun φ ↦ φ.val.app (op ⊤) (one (X.restrict W.isOpenEmbedding).sheaf))
      (singleObjXSelf_inv_comp_singleMap_comp_f (restrictMod X W) _ γ)).trans
    ((congrArg (((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).inv ≫
        γ.f 0).val.app (op (topOpen X W)))
        (PresheafOfModules.unit_map_one _ (homOfLE le_top : topOpen X W ⟶ ⊤).op).symm).trans
      (PresheafOfModules.naturality_apply _ _ _))

/-- The open `topOpen X W` is monotone in `W`. -/
theorem topOpen_mono {W U : Opens X} (h : W ≤ U) : topOpen X W ≤ topOpen X U := by
  rw [topOpen_eq, topOpen_eq]
  exact h

/-- Every morphism `α : Q(O_X[0]) ⟶ Q(F)` is `Q(γ) ≫ Q(f)⁻¹` for a morphism `γ : O_X[0] ⟶ G` and a
quasi-isomorphism `f : F ⟶ G`, and every point has an open neighbourhood `U` with a cocycle `t` of
`F` over `U` of degree `0` such that `f(t)` differs from the cocycle of `γ` by a boundary. -/
theorem exists_local_cocycle_data [HasDerivedCategory.{d} (Mod X.sheaf)]
    (F : Complexes X.sheaf)
    (α : DerivedCategory.Q.obj (unitComplexR X.sheaf) ⟶ DerivedCategory.Q.obj F) (x : X) :
    ∃ (G : Complexes X.sheaf) (γ : unitComplexR X.sheaf ⟶ G) (f : F ⟶ G)
      (_ : IsIso (DerivedCategory.Q.map f)),
      α = DerivedCategory.Q.map γ ≫ inv (DerivedCategory.Q.map f) ∧
      ∃ U : Opens X, x ∈ U ∧ ∃ (t : (F.X 0).val.obj (op (topOpen X U)))
        (_ : (F.d 0 1).val.app (op (topOpen X U)) t = 0)
        (u : (G.X (-1)).val.obj (op (topOpen X U))),
        (f.f 0).val.app (op (topOpen X U)) t =
          res (G.X 0) le_top (cocycleOf γ) + (G.d (-1) 0).val.app (op (topOpen X U)) u := by
  obtain ⟨G, γ, f, hf, hfac⟩ := DerivedCategory.left_fac (C := Mod X.sheaf) α
  have hfq : QuasiIso f := (DerivedCategory.isIso_Q_map_iff_quasiIso (C := Mod X.sheaf) f).mp hf
  obtain ⟨U, hxU, β, ⟨H⟩⟩ := RingedSpace.exists_local_lift_homotopy_restrictModules
    γ f 0 (isStrictlyPerfect_unitComplex X)
    (fun j hj ↦ HomologicalComplex.isZero_single_obj_X _ _ _ _ (by lia))
    (fun j _ ↦ (quasiIsoAt_iff_isIso_homologyMap f j).1 (hfq.quasiIsoAt j))
    (@IsIso.epi_of_iso _ _ _ _ _ ((quasiIsoAt_iff_isIso_homologyMap f 0).1 (hfq.quasiIsoAt 0))) x
  have hid := (cocycleOf_eq_add_of_homotopy (H.compLeft (restrictUnitComplexIso X U).inv)).trans
    (congrArg (· + _) (cocycleOf_restrict X U γ))
  exact ⟨G, γ, f, hf, hfac, U, hxU, _, cocycleOf_d ((restrictUnitComplexIso X U).inv ≫ β), _, hid⟩

/-- Let `α = Q(γ) ≫ Q(f)⁻¹ : Q(O_X[0]) ⟶ Q(F)` with a quasi-isomorphism `f`, and let `t` be a
cocycle of `F` over `U` such that `f(t)` differs from the cocycle of `γ` by a boundary. For `W ≤ U`,
the restriction of `α` to `W` is given by the morphism out of `O_{X|_W}[0]` that sends `1` to the
restriction of `t`. -/
theorem restrict_map_eq_cocycleHom [HasDerivedCategory.{d} (Mod X.sheaf)] {W U : Opens X}
    [HasDerivedCategory.{d'} (Mod (X.restrict W.isOpenEmbedding).sheaf)]
    {F G : Complexes X.sheaf}
    (α : DerivedCategory.Q.obj (unitComplexR X.sheaf) ⟶ DerivedCategory.Q.obj F)
    (γ : unitComplexR X.sheaf ⟶ G) (f : F ⟶ G) (hf : IsIso (DerivedCategory.Q.map f))
    (hfac : α = DerivedCategory.Q.map γ ≫ inv (DerivedCategory.Q.map f)) (hW : W ≤ U)
    (t : (F.X 0).val.obj (op (topOpen X U))) (ht : (F.d 0 1).val.app (op (topOpen X U)) t = 0)
    (u : (G.X (-1)).val.obj (op (topOpen X U)))
    (hid : (f.f 0).val.app (op (topOpen X U)) t =
      res (G.X 0) le_top (cocycleOf γ) + (G.d (-1) 0).val.app (op (topOpen X U)) u) :
    (restrictMod X W).mapDerivedCategory.map α ≫
        (restrictMod X W).mapDerivedCategoryFactors.hom.app F =
      (restrictMod X W).mapDerivedCategoryFactors.hom.app (unitComplexR X.sheaf) ≫
        DerivedCategory.Q.map ((restrictUnitComplexIso X W).hom ≫
          cocycleHom (((restrictMod X W).mapHomologicalComplex (ComplexShape.up ℤ)).obj F)
            (res (F.X 0) (topOpen_mono X hW) t) (restrict_cocycle (topOpen_mono X hW) t ht)) :=
  Functor.mapDerivedCategory_map_eq_of_Q_eq (restrictMod X W) α γ f hf hfac _
    (Q_map_iso_comp_cocycleHom_comp (restrictUnitComplexIso X W) _ _ _ _ _
      ((restrict_cocycle_identity f (topOpen_mono X hW) _ _ _ hid).trans
        (congrArg (· + _) (cocycleOf_restrict X W γ).symm)))

open DCAG.Cohomology.MonoidalComplexes in
/-- Let `s : S ⟶ M^• ⊗ N^•` be a morphism of complexes that corresponds to `Q(j) ▷ Q(N^•)` under an
isomorphism `Q(S) ≅ Q(K) ⊗^L Q(N^•)`. If over an open `W` the coevaluation of `M ⊣ N` is given by
the cocycle `s(t)` for a cocycle `t` of `S|_W`, then `M|_W` is a retract of `K|_W`. -/
theorem nonempty_retract_restrict [HasDerivedCategory.{d} (Mod X.sheaf)] (W : Opens X)
    [HasDerivedCategory.{d'} (Mod (X.restrict W.isOpenEmbedding).sheaf)]
    (M N : DerivedModules X.sheaf)
    (pair : letI := derivedCategoryMonoidalCategory X; ExactPairing M N)
    (Mc Nc : Complexes X.sheaf) (eM : DerivedCategory.Q.obj Mc ≅ M)
    (eN : DerivedCategory.Q.obj Nc ≅ N) (hM : KFlat X.sheaf Mc) (hN : KFlat X.sheaf Nc)
    (K S : Complexes X.sheaf) (j : K ⟶ Mc) :
    letI := cochainComplexMonoidalCategory X
    letI := derivedCategoryMonoidalCategory X
    ∀ (s : S ⟶ Mc ⊗ Nc)
      (Θ : DerivedCategory.Q.obj S ≅ DerivedCategory.Q.obj K ⊗ DerivedCategory.Q.obj Nc)
      (_ : Θ.hom ≫ (DerivedCategory.Q.map j ▷ DerivedCategory.Q.obj Nc) =
        DerivedCategory.Q.map s ≫ ((symmetricMonoidalDerivedCategory X).comparison Mc Nc hM hN).inv)
      (t : ((((restrictMod X W).mapHomologicalComplex (ComplexShape.up ℤ)).obj S).X 0).val.obj
        (op ⊤))
      (ht : ((((restrictMod X W).mapHomologicalComplex (ComplexShape.up ℤ)).obj S).d 0 1).val.app
        (op ⊤) t = 0),
      (restrictMod X W).mapDerivedCategory.map (coevaluationUnitHom X Mc Nc hM hN
          (letI := pair
           η_ M N ≫ (eM.inv ⊗ₘ eN.inv))) ≫
          (restrictMod X W).mapDerivedCategoryFactors.hom.app (Mc ⊗ Nc) =
        (restrictMod X W).mapDerivedCategoryFactors.hom.app (unitComplexR X.sheaf) ≫
          DerivedCategory.Q.map ((restrictUnitComplexIso X W).hom ≫
            cocycleHom (((restrictMod X W).mapHomologicalComplex (ComplexShape.up ℤ)).obj (Mc ⊗ Nc))
              (((((restrictMod X W).mapHomologicalComplex (ComplexShape.up ℤ)).map s).f 0).val.app
                (op ⊤) t)
              (cocycleHom_d_comp t ht (((restrictMod X W).mapHomologicalComplex
                (ComplexShape.up ℤ)).map s))) →
      Nonempty (Retract ((restrictMod X W).mapDerivedCategory.obj M)
        ((restrictMod X W).mapDerivedCategory.obj (DerivedCategory.Q.obj K))) := by
  let := cochainComplexMonoidalCategory X
  let := derivedCategoryMonoidalCategory X
  let := pair
  intro s Θ hΘ t ht hβ
  let := derivedCategoryMonoidalCategory (X.restrict W.isOpenEmbedding)
  let := restrictDerivedMonoidal X W
  exact nonempty_retract_map_of_factorization (restrictMod X W).mapDerivedCategory M N
    (symmetricMonoidalDerivedCategory X).unitIso eM eN
    ((symmetricMonoidalDerivedCategory X).comparison Mc Nc hM hN) (DerivedCategory.Q.map j)
    (DerivedCategory.Q.map s) Θ hΘ
    ((restrictMod X W).mapDerivedCategoryFactors.app (unitComplexR X.sheaf))
    ((restrictMod X W).mapDerivedCategoryFactors.app S)
    ((restrictMod X W).mapDerivedCategoryFactors.app (Mc ⊗ Nc))
    (DerivedCategory.Q.map (((restrictMod X W).mapHomologicalComplex (ComplexShape.up ℤ)).map s))
    ((restrictMod X W).mapDerivedCategoryFactors_hom_naturality s)
    (DerivedCategory.Q.map ((restrictUnitComplexIso X W).hom ≫
      cocycleHom (((restrictMod X W).mapHomologicalComplex (ComplexShape.up ℤ)).obj S) t ht))
    (hβ.trans (congrArg (_ ≫ ·) ((congrArg DerivedCategory.Q.map ((congrArg (_ ≫ ·)
      (cocycleHom_comp t ht _)).symm.trans (Category.assoc _ _ _).symm)).trans
        (DerivedCategory.Q.map_comp _ _))))

end DCAG.Cohomology.LeftDualPerfect
