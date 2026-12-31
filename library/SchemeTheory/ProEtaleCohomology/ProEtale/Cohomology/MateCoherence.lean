/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProEtale/Cohomology/MateCoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import SchemeTheory.TopologiesOnSchemes.Etale.BaseChangeCommutation

/-!
# Mates of squares of adjunctions

The mates correspondence `CategoryTheory.mateEquiv` takes a 2-square whose sides are left adjoints
to one whose sides are the right adjoints. This file computes mates for slice categories, for
categories of sheaves and for restrictions of adjunctions.

## Main definitions

* `CategoryTheory.overMapCommSquare`: the square of composition functors on slice categories that a
  commutative square defines.

## Main results

* `CategoryTheory.mateEquiv_overMapCommSquare`: for a cartesian square, its mate is the inverse of
  the base change isomorphism.
* `CategoryTheory.mateEquiv_sheafPushforwardContinuousNatTrans`: mates commute with the passage from
  continuous functors to categories of sheaves.
* `CategoryTheory.mateEquiv_restrictFullyFaithful_app`: mates commute with the restriction of
  adjunctions along fully faithful functors.

## References

* [Stacks Project, Tag 09AA](https://stacks.math.columbia.edu/tag/09AA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory

/-- If `a = b` and `u`, `u'`, `v`, `v'` are identities, then `u ≫ u' ≫ a = b ≫ v ≫ v'`. -/
theorem comp_comp_eq_comp_comp_of_eq_id {C : Type*} [Category C] {X Y : C}
    {u u' : X ⟶ X} {v v' : Y ⟶ Y} {a b : X ⟶ Y} (hab : a = b)
    (hu : u = 𝟙 X) (hu' : u' = 𝟙 X) (hv : v = 𝟙 Y) (hv' : v' = 𝟙 Y) :
    u ≫ u' ≫ a = b ≫ v ≫ v' := by
  simp [hu, hu', hv, hv', hab]

section OverBeckChevalley

variable {C : Type*} [Category C] [Limits.HasPullbacks C] {T' T S' S : C}
  (g' : T' ⟶ T) (f' : T' ⟶ S') (f : T ⟶ S) (g : S' ⟶ S) (hw : g' ≫ f = f' ≫ g)

/-- For a commutative square `g' ≫ f = f' ≫ g`, the isomorphism `f_! ∘ g'_! ≅ g_! ∘ f'_!` of
functors on slice categories, where `f_!` is composition with `f`. -/
def overMapCommSquare : Over.map g' ⋙ Over.map f ≅ Over.map f' ⋙ Over.map g :=
  (Over.mapComp g' f).symm ≪≫ eqToIso (congrArg Over.map hw) ≪≫ Over.mapComp f' g

/-- For a cartesian square, the mate of `f_! ∘ g'_! ≅ g_! ∘ f'_!` for the adjunctions `f_! ⊣ f^*`
and `f'_! ⊣ f'^*` is the inverse of the base change isomorphism
`CategoryTheory.overPullbackBaseChangeIso`. -/
theorem mateEquiv_overMapCommSquare (h : IsPullback g' f' f g) :
    mateEquiv (Over.mapPullbackAdj f') (Over.mapPullbackAdj f)
        (TwoSquare.mk _ _ _ _ (overMapCommSquare g' f' f g h.w).hom) =
      TwoSquare.mk _ _ _ _ (overPullbackBaseChangeIso g' f' f g h).inv := by
  ext X
  apply pullback.hom_ext
  · simp [overMapCommSquare, overPullbackBaseChangeIso]
  · simp [overMapCommSquare, overPullbackBaseChangeIso]

end OverBeckChevalley

section SheafPushforward

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ t u

variable {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  {C₃ : Type u₃} [Category.{v₃} C₃] {C₄ : Type u₄} [Category.{v₄} C₄]
  {A : Type u} [Category.{t} A]
  {L₁ : C₁ ⥤ C₂} {R₁ : C₂ ⥤ C₁} {L₂ : C₃ ⥤ C₄} {R₂ : C₄ ⥤ C₃}
  {G : C₁ ⥤ C₃} {H : C₂ ⥤ C₄}
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
  (J₁ : GrothendieckTopology C₁) (J₂ : GrothendieckTopology C₂)
  (J₃ : GrothendieckTopology C₃) (J₄ : GrothendieckTopology C₄)
  [L₁.IsContinuous J₁ J₂] [R₁.IsContinuous J₂ J₁]
  [L₂.IsContinuous J₃ J₄] [R₂.IsContinuous J₄ J₃]
  [G.IsContinuous J₁ J₃] [H.IsContinuous J₂ J₄]

/-- Let `L₁ ⊣ R₁` and `L₂ ⊣ R₂` be adjunctions of continuous functors between sites, and let `α` be
a 2-square with sides `L₁`, `L₂` and continuous functors `G`, `H`. The mate of the square that `α`
induces on categories of sheaves is the square that the mate of `α` induces. -/
theorem mateEquiv_sheafPushforwardContinuousNatTrans (α : TwoSquare G L₁ L₂ H) :
    letI := Functor.isContinuous_comp G L₂ J₁ J₃ J₄
    letI := Functor.isContinuous_comp L₁ H J₁ J₂ J₄
    letI := Functor.isContinuous_comp R₁ G J₂ J₁ J₃
    letI := Functor.isContinuous_comp H R₂ J₂ J₄ J₃
    mateEquiv (adj₂.sheafPushforwardContinuous (E := A) J₃ J₄)
        (adj₁.sheafPushforwardContinuous (E := A) J₁ J₂)
        (TwoSquare.mk (H.sheafPushforwardContinuous A J₂ J₄)
          (L₂.sheafPushforwardContinuous A J₃ J₄)
          (L₁.sheafPushforwardContinuous A J₁ J₂)
          (G.sheafPushforwardContinuous A J₁ J₃)
          (Functor.sheafPushforwardContinuousNatTrans α A J₁ J₄)) =
      TwoSquare.mk (R₂.sheafPushforwardContinuous A J₄ J₃)
        (G.sheafPushforwardContinuous A J₁ J₃)
        (H.sheafPushforwardContinuous A J₂ J₄)
        (R₁.sheafPushforwardContinuous A J₂ J₁)
        (Functor.sheafPushforwardContinuousNatTrans
          (mateEquiv adj₁ adj₂ α) A J₂ J₃) := by
  ext X U : 5
  simp [Functor.sheafPushforwardContinuousNatTrans]
  dsimp [Functor.sheafPushforwardContinuous]

end SheafPushforward

section Restrict

variable {C C' D D' E E' F F' : Type*}
  [Category C] [Category C'] [Category D] [Category D'] [Category E] [Category E']
  [Category F] [Category F']
  {iC : C ⥤ C'} {iD : D ⥤ D'} {iE : E ⥤ E'} {iF : F ⥤ F'}
  (hiC : iC.FullyFaithful) (hiD : iD.FullyFaithful)
  (hiE : iE.FullyFaithful) (hiF : iF.FullyFaithful)
  {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₁' : C' ⥤ D'} {R₁' : D' ⥤ C'}
  {L₂ : E ⥤ F} {R₂ : F ⥤ E} {L₂' : E' ⥤ F'} {R₂' : F' ⥤ E'}
  {G : C ⥤ E} {H : D ⥤ F} {G' : C' ⥤ E'} {H' : D' ⥤ F'}
  (adj₁' : L₁' ⊣ R₁') (adj₂' : L₂' ⊣ R₂')
  (c₁₁ : iC ⋙ L₁' ≅ L₁ ⋙ iD) (c₂₁ : iD ⋙ R₁' ≅ R₁ ⋙ iC)
  (c₁₂ : iE ⋙ L₂' ≅ L₂ ⋙ iF) (c₂₂ : iF ⋙ R₂' ≅ R₂ ⋙ iE)
  (cG : iC ⋙ G' ≅ G ⋙ iE) (cH : iD ⋙ H' ≅ H ⋙ iF)

/-- The counit of an adjunction restricted along fully faithful functors `iC` and `iD` is the counit
of the given adjunction, up to the two isomorphisms that commute the functors with `iC` and `iD`. -/
theorem Adjunction.map_comm_restrictFullyFaithful_counit (X : D) :
    L₁'.map (c₂₁.inv.app X) ≫ adj₁'.counit.app (iD.obj X) =
      c₁₁.hom.app (R₁.obj X) ≫
        iD.map ((adj₁'.restrictFullyFaithful hiC hiD c₁₁ c₂₁).counit.app X) := by
  rw [Adjunction.map_restrictFullyFaithful_counit_app]
  simp

/-- Let `adj₁'` and `adj₂'` be adjunctions and restrict them along fully faithful functors. If
2-squares `α` and `α'` for the restricted and the given adjunctions agree, then so do their mates.
-/
theorem mateEquiv_restrictFullyFaithful_app
    (α : TwoSquare G L₁ L₂ H) (α' : TwoSquare G' L₁' L₂' H')
    (hα : ∀ c : C, L₂'.map (cG.hom.app c) ≫ c₁₂.hom.app (G.obj c) ≫
        iF.map (α.app c) =
      α'.app (iC.obj c) ≫ H'.map (c₁₁.hom.app c) ≫ cH.hom.app (L₁.obj c))
    (d : D) :
    G'.map (c₂₁.hom.app d) ≫ cG.hom.app (R₁.obj d) ≫
        iE.map ((mateEquiv (adj₁'.restrictFullyFaithful hiC hiD c₁₁ c₂₁)
          (adj₂'.restrictFullyFaithful hiE hiF c₁₂ c₂₂) α).app d) =
      (mateEquiv adj₁' adj₂' α').app (iD.obj d) ≫ R₂'.map (cH.hom.app d) ≫
        c₂₂.hom.app (H.obj d) := by
  have nat12 : ∀ {Y Y' : E} (φ : Y ⟶ Y'),
      L₂'.map (iE.map φ) ≫ c₁₂.hom.app Y' = c₁₂.hom.app Y ≫ iF.map (L₂.map φ) :=
    fun φ ↦ c₁₂.hom.naturality φ
  have natα' : ∀ {X Y : C'} (χ : X ⟶ Y),
      L₂'.map (G'.map χ) ≫ α'.app Y = α'.app X ≫ H'.map (L₁'.map χ) :=
    fun χ ↦ α'.naturality χ
  have natH : ∀ {X Y : D} (ψ : X ⟶ Y),
      cH.hom.app X ≫ iF.map (H.map ψ) = H'.map (iD.map ψ) ≫ cH.hom.app Y :=
    fun ψ ↦ (cH.hom.naturality ψ).symm
  rw [← cancel_mono (c₂₂.inv.app (H.obj d))]
  simp only [Category.assoc, Iso.hom_inv_id_app]
  apply (adj₂'.homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc,
    Functor.map_id, Category.id_comp, Functor.comp_obj]
  rw [Adjunction.map_comm_restrictFullyFaithful_counit hiE hiF adj₂' c₁₂ c₂₂ (H.obj d),
    reassoc_of% nat12, ← Functor.map_comp iF,
    mateEquiv_counit, Functor.map_comp, reassoc_of% hα (R₁.obj d),
    reassoc_of% natα', natH, Adjunction.map_restrictFullyFaithful_counit_app]
  simp

end Restrict

end CategoryTheory
