/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativeDescentAffineSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentAffineOpen
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.Colimit.ExtensionScalars

/-!
# The rings of the relative descent situation over an affine open of the base

Consider a relative descent situation (`AlgebraicGeometry.RelativeDescentSituation`,
[Stacks, Tag 0DI6]): a limit `S = lim Sᵢ` of quasi-compact and quasi-separated schemes with affine
transition morphisms, a flat morphism `X₀ ⟶ S₀` of finite presentation over one stage, and its base
changes `Xᵢ` and `X` to `Sᵢ` and `S`.  Let `W₀` be an affine open of `S₀`
and `V₀` an affine open of `X₀` contained in the preimage of `W₀`.  Write `gᵢ : Sᵢ ⟶ S₀` and
`g : S ⟶ S₀`, and `R₀ = Γ(W₀)`, `Rᵢ = Γ(gᵢ⁻¹(W₀))`, `R = Γ(g⁻¹(W₀))`, `A₀ = Γ(V₀)`.  Then
`R = colim Rᵢ`, the map `R₀ ⟶ A₀` is flat of finite presentation, and the parts `Vᵢ` and `V` of
`Xᵢ` and `X` over `V₀` are affine with rings `Rᵢ ⊗_{R₀} A₀` and `R ⊗_{R₀} A₀`.  These are the data
from which morphisms in the derived categories of rings descend ([Stacks, Tag 0DHX]).

## Main definitions

* `AlgebraicGeometry.RelativeDescentSituation.laterIndexEquivOver`: the stages at or beyond the
  fixed one are the opposite of the slice of the index category over the fixed index.
* `AlgebraicGeometry.RelativeDescentSituation.baseRingDiagram`,
  `AlgebraicGeometry.RelativeDescentSituation.baseRingAlgDiagram`: the diagram `i ↦ Rᵢ` of rings and
  of `R₀`-algebras.
* `AlgebraicGeometry.RelativeDescentSituation.baseRingCocone`,
  `AlgebraicGeometry.RelativeDescentSituation.baseRingAlgCocone`: the cocones with vertex `R`.
* `AlgebraicGeometry.RelativeDescentSituation.restrictToBasePreimage`,
  `AlgebraicGeometry.RelativeDescentSituation.restrictToBasePreimageLimit`: the morphisms
  `Vᵢ ⟶ gᵢ⁻¹(W₀)` and `V ⟶ g⁻¹(W₀)`.
* `AlgebraicGeometry.RelativeDescentSituation.stageAlgebraIsoSections`,
  `AlgebraicGeometry.RelativeDescentSituation.limitAlgebraIsoSections`: the isomorphisms
  `Rᵢ ⊗_{R₀} A₀ ≅ Γ(Vᵢ)` and `R ⊗_{R₀} A₀ ≅ Γ(V)`.

## Main results

* `AlgebraicGeometry.RelativeDescentSituation.isColimitBaseRingCocone`,
  `AlgebraicGeometry.RelativeDescentSituation.isColimitBaseRingAlgCocone`: `R = colim Rᵢ`, as rings
  and as `R₀`-algebras.
* `AlgebraicGeometry.RelativeDescentSituation.isPullback_restrictToBasePreimage`,
  `AlgebraicGeometry.RelativeDescentSituation.isPullback_restrictToBasePreimageLimit`:
  `Vᵢ = gᵢ⁻¹(W₀) ×_{W₀} V₀` and `V = g⁻¹(W₀) ×_{W₀} V₀`.
* `AlgebraicGeometry.RelativeDescentSituation.isPushout_appTop_restrictToBasePreimage`,
  `AlgebraicGeometry.RelativeDescentSituation.isPushout_appTop_restrictToBasePreimageLimit`: the
  rings of `Vᵢ` and `V` are the pushouts `Rᵢ ⊗_{R₀} A₀` and `R ⊗_{R₀} A₀`.
* `AlgebraicGeometry.RelativeDescentSituation.moduleFlat_appTop_resLE`,
  `AlgebraicGeometry.RelativeDescentSituation.algebraFinitePresentation_appTop_resLE`: the
  `R₀`-algebra `A₀` is flat and of finite presentation.

## References

* [Stacks Project, Tag 0DI6](https://stacks.math.columbia.edu/tag/0DI6)
* [Stacks Project, Tag 0DHX](https://stacks.math.columbia.edu/tag/0DHX)
* [Stacks Project, Tag 01YX](https://stacks.math.columbia.edu/tag/01YX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped TensorProduct

universe v u

namespace AlgebraicGeometry.RelativeDescentSituation

variable {I : Type v} [Preorder I] [IsDirected I (· ≤ ·)] (D : RelativeDescentSituation.{v, u} I)

attribute [local implicit_reducible] restrict

/-! ### The stages as a diagram -/

/-- The transition morphism `Xⱼ ⟶ Xᵢ` lies over the transition morphism `Sⱼ ⟶ Sᵢ`. -/
theorem transition_comp_snd {i j : D.LaterIndex} (h : i.1 ≤ j.1) :
    D.transition h ≫ pullback.snd D.X₀.hom (D.baseMap i) =
      pullback.snd D.X₀.hom (D.baseMap j) ≫ D.descent.system.map (homOfLE h).op :=
  pullback.lift_snd _ _ _

/-- The projection `X ⟶ Xᵢ` from the limit lies over the projection `S ⟶ Sᵢ`. -/
theorem projection_comp_snd (i : D.LaterIndex) :
    D.projection i ≫ pullback.snd D.X₀.hom (D.baseMap i) =
      pullback.snd D.X₀.hom (D.descent.limitCone.π.app (op D.descent.base)) ≫
        D.descent.limitCone.π.app (op i.1) :=
  pullback.lift_snd _ _ _

/-- The composite `Sⱼ ⟶ Sᵢ ⟶ S₀` of transition morphisms is the transition morphism `Sⱼ ⟶ S₀`. -/
theorem baseMap_comp_eq {i j : D.LaterIndex} (h : i.1 ≤ j.1) :
    D.descent.system.map (homOfLE h).op ≫ D.baseMap i = D.baseMap j := by
  rw [← Functor.map_comp]
  exact congrArg _ (Subsingleton.elim _ _)

/-! ### The later stages as the slice over the fixed index -/

/-- The functor from the stages at or beyond the fixed stage `i₀` to the opposite of the slice of
the index category over `i₀`, sending `i` to the object `op i ⟶ op i₀`. -/
def laterIndexToOver : D.LaterIndex ⥤ (Over (op D.descent.base))ᵒᵖ where
  obj i := op (Over.mk (homOfLE i.2).op)
  map h := op (Over.homMk (homOfLE (leOfHom h)).op (Subsingleton.elim _ _))
  map_id _ := Quiver.Hom.unop_inj (Over.OverMorphism.ext (Subsingleton.elim _ _))
  map_comp _ _ := Quiver.Hom.unop_inj (Over.OverMorphism.ext (Subsingleton.elim _ _))

/-- The functor `laterIndexToOver` is faithful. -/
instance : (D.laterIndexToOver).Faithful where
  map_injective _ := Subsingleton.elim _ _

/-- The functor `laterIndexToOver` is full. -/
instance : (D.laterIndexToOver).Full where
  map_surjective f := ⟨homOfLE (leOfHom f.unop.left.unop),
    Quiver.Hom.unop_inj (Over.OverMorphism.ext (Subsingleton.elim _ _))⟩

/-- The functor `laterIndexToOver` is essentially surjective. -/
instance : (D.laterIndexToOver).EssSurj where
  mem_essImage b :=
    ⟨⟨b.unop.left.unop, leOfHom b.unop.hom.unop⟩,
      ⟨(Iso.op (Over.isoMk (Iso.refl _) (Subsingleton.elim _ _))).symm⟩⟩

/-- The functor `laterIndexToOver` is an equivalence of categories. -/
instance : (D.laterIndexToOver).IsEquivalence where

/-- **The stages at or beyond the fixed stage are the opposite of the slice of the index category
over the fixed index.** -/
def laterIndexEquivOver : D.LaterIndex ≌ (Over (op D.descent.base))ᵒᵖ :=
  D.laterIndexToOver.asEquivalence

/-- The stages at or beyond the fixed stage form a filtered category. -/
theorem isFiltered_laterIndex : IsFiltered D.LaterIndex :=
  have := D.nonempty_laterIndex
  have := D.isDirected_laterIndex
  inferInstance

/-! ### The affine opens of the inverse system over an affine open of the fixed base -/

variable (W₀ : (D.descent.system.obj (op D.descent.base)).Opens)

/-- **The preimage `gᵢ⁻¹(W₀)` of an affine open of `S₀` in a stage `Sᵢ` is an affine open.** -/
theorem isAffineOpen_preimage_baseMap (hW₀ : IsAffineOpen W₀) (i : D.LaterIndex) :
    IsAffineOpen (D.baseMap i ⁻¹ᵁ W₀) :=
  have := D.isAffineHom_baseMap i
  hW₀.preimage (D.baseMap i)

/-- **The preimage `g⁻¹(W₀)` of an affine open of `S₀` in the limit `S` is an affine open.**  See
also [Stacks, Tag 01YX]. -/
theorem isAffineOpen_preimage_baseProjection (hW₀ : IsAffineOpen W₀) :
    IsAffineOpen (D.descent.limitCone.π.app (op D.descent.base) ⁻¹ᵁ W₀) :=
  have := D.isAffineHom_baseProjection ⟨D.descent.base, le_refl _⟩
  hW₀.preimage _

/-! ### The system of rings `Rᵢ` and its colimit -/

/-- The morphism `gⱼ⁻¹(W₀) ⟶ gᵢ⁻¹(W₀)` that `Sⱼ ⟶ Sᵢ` induces on the preimages of `W₀`. -/
def basePreimageTransition {i j : D.LaterIndex} (h : i.1 ≤ j.1) :
    (D.baseMap j ⁻¹ᵁ W₀ : _).toScheme ⟶ (D.baseMap i ⁻¹ᵁ W₀ : _).toScheme :=
  (D.descent.system.map (homOfLE h).op).resLE (D.baseMap i ⁻¹ᵁ W₀) (D.baseMap j ⁻¹ᵁ W₀)
    (le_of_eq (by rw [← Scheme.Hom.comp_preimage, D.baseMap_comp_eq h]))

/-- The morphism `gⱼ⁻¹(W₀) ⟶ gᵢ⁻¹(W₀)` is the restriction of `Sⱼ ⟶ Sᵢ`. -/
theorem basePreimageTransition_comp_ι {i j : D.LaterIndex} (h : i.1 ≤ j.1) :
    D.basePreimageTransition W₀ h ≫ (D.baseMap i ⁻¹ᵁ W₀).ι =
      (D.baseMap j ⁻¹ᵁ W₀).ι ≫ D.descent.system.map (homOfLE h).op :=
  Scheme.Hom.resLE_comp_ι _ _

/-- The transition morphism from `gᵢ⁻¹(W₀)` to itself is the identity. -/
theorem basePreimageTransition_refl (i : D.LaterIndex) :
    D.basePreimageTransition W₀ (le_refl i.1) = 𝟙 _ :=
  (cancel_mono (D.baseMap i ⁻¹ᵁ W₀).ι).mp <| by
    rw [D.basePreimageTransition_comp_ι W₀ (le_refl i.1),
      Subsingleton.elim (homOfLE (le_refl i.1)).op (𝟙 (op i.1)), D.descent.system.map_id,
      Category.comp_id, Category.id_comp]

/-- The transition morphisms between the preimages of `W₀` compose. -/
theorem basePreimageTransition_comp {i j k : D.LaterIndex} (hij : i.1 ≤ j.1) (hjk : j.1 ≤ k.1) :
    D.basePreimageTransition W₀ hjk ≫ D.basePreimageTransition W₀ hij =
      D.basePreimageTransition W₀ (hij.trans hjk) :=
  (cancel_mono (D.baseMap i ⁻¹ᵁ W₀).ι).mp <| by
    rw [Category.assoc, D.basePreimageTransition_comp_ι W₀ hij, ← Category.assoc,
      D.basePreimageTransition_comp_ι W₀ hjk, Category.assoc, ← Functor.map_comp,
      D.basePreimageTransition_comp_ι W₀ (hij.trans hjk)]
    exact congrArg (fun m ↦ (D.baseMap k ⁻¹ᵁ W₀).ι ≫ D.descent.system.map m)
      (Subsingleton.elim _ _)

/-- A morphism between the preimages of `W` that is the restriction of a morphism `t : X ⟶ Y` over
`Z` is a morphism over `W`. -/
private theorem comp_morphismRestrict_of_comp_ι {X Y Z : Scheme.{u}} {W : Z.Opens} (b : Y ⟶ Z)
    (c : X ⟶ Z) (t : X ⟶ Y) (ht : t ≫ b = c) (x : (c ⁻¹ᵁ W).toScheme ⟶ (b ⁻¹ᵁ W).toScheme)
    (hx : x ≫ (b ⁻¹ᵁ W).ι = (c ⁻¹ᵁ W).ι ≫ t) : x ≫ (b ∣_ W) = c ∣_ W :=
  (cancel_mono W.ι).mp <| by
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hx, Category.assoc, ht,
      morphismRestrict_ι]

/-- The transition morphisms between the preimages of `W₀` lie over `W₀`. -/
theorem basePreimageTransition_comp_morphismRestrict {i j : D.LaterIndex} (h : i.1 ≤ j.1) :
    D.basePreimageTransition W₀ h ≫ (D.baseMap i ∣_ W₀) = D.baseMap j ∣_ W₀ :=
  comp_morphismRestrict_of_comp_ι _ _ _ (D.baseMap_comp_eq h) _
    (D.basePreimageTransition_comp_ι W₀ h)

/-- The diagram `i ↦ gᵢ⁻¹(W₀)` in the opposite category of schemes. -/
def basePreimageOpFunctor : D.LaterIndex ⥤ Scheme.{u}ᵒᵖ where
  obj i := op (D.baseMap i ⁻¹ᵁ W₀ : _).toScheme
  map h := (D.basePreimageTransition W₀ (leOfHom h)).op
  map_id i := Quiver.Hom.unop_inj (D.basePreimageTransition_refl W₀ i)
  map_comp h h' :=
    Quiver.Hom.unop_inj (D.basePreimageTransition_comp W₀ (leOfHom h) (leOfHom h')).symm

/-- The diagram `i ↦ Rᵢ = Γ(gᵢ⁻¹(W₀))` of rings. -/
def baseRingDiagram : D.LaterIndex ⥤ CommRingCat.{u} :=
  D.basePreimageOpFunctor W₀ ⋙ Scheme.Γ

/-- The structure maps `R₀ ⟶ Rᵢ`, as a natural transformation from the constant diagram. -/
def baseRingUnit :
    (Functor.const D.LaterIndex).obj Γ(W₀.toScheme, ⊤) ⟶ D.baseRingDiagram W₀ where
  app i := (D.baseMap i ∣_ W₀).appTop
  naturality _ _ h := by
    simp only [Functor.const_obj_map]
    exact congrArg Scheme.Hom.appTop
      (D.basePreimageTransition_comp_morphismRestrict W₀ (leOfHom h)).symm

/-- The morphism `g⁻¹(W₀) ⟶ gᵢ⁻¹(W₀)` that `S ⟶ Sᵢ` induces on the preimages of `W₀`. -/
def baseProjectionPreimage (i : D.LaterIndex) :
    (D.descent.limitCone.π.app (op D.descent.base) ⁻¹ᵁ W₀ : _).toScheme ⟶
      (D.baseMap i ⁻¹ᵁ W₀ : _).toScheme :=
  (D.descent.limitCone.π.app (op i.1)).resLE (D.baseMap i ⁻¹ᵁ W₀)
    (D.descent.limitCone.π.app (op D.descent.base) ⁻¹ᵁ W₀)
    (le_of_eq (by rw [← Scheme.Hom.comp_preimage, D.descent.limitCone.w (homOfLE i.2).op]))

/-- The morphism `g⁻¹(W₀) ⟶ gᵢ⁻¹(W₀)` is the restriction of `S ⟶ Sᵢ`. -/
theorem baseProjectionPreimage_comp_ι (i : D.LaterIndex) :
    D.baseProjectionPreimage W₀ i ≫ (D.baseMap i ⁻¹ᵁ W₀).ι =
      (D.descent.limitCone.π.app (op D.descent.base) ⁻¹ᵁ W₀).ι ≫
        D.descent.limitCone.π.app (op i.1) :=
  Scheme.Hom.resLE_comp_ι _ _

/-- The projections `g⁻¹(W₀) ⟶ gᵢ⁻¹(W₀)` lie over `W₀`. -/
theorem baseProjectionPreimage_comp_morphismRestrict (i : D.LaterIndex) :
    D.baseProjectionPreimage W₀ i ≫ (D.baseMap i ∣_ W₀) =
      D.descent.limitCone.π.app (op D.descent.base) ∣_ W₀ :=
  comp_morphismRestrict_of_comp_ι _ _ _ (D.descent.limitCone.w (homOfLE i.2).op) _
    (D.baseProjectionPreimage_comp_ι W₀ i)

/-- The cocone on `i ↦ Rᵢ` with vertex `R = Γ(g⁻¹(W₀))`. -/
def baseRingCocone : Cocone (D.baseRingDiagram W₀) :=
  (Scheme.Γ.mapCocone
    (EventualLimit.preimageCone D.descent.system D.descent.limitCone
      (op D.descent.base) W₀).op).whisker D.laterIndexToOver

/-- **`R = colim Rᵢ`**, as rings. -/
def isColimitBaseRingCocone (hW₀ : IsAffineOpen W₀) : IsColimit (D.baseRingCocone W₀) :=
  have : Nonempty I := ⟨D.descent.base⟩
  have : ∀ {a b : Iᵒᵖ} (g : a ⟶ b), IsAffineHom (D.descent.system.map g) :=
    fun g ↦ D.descent.transition_affine g
  have : ∀ k : (Over (op D.descent.base))ᵒᵖ,
      IsAffine (((EventualLimit.preimageDiagram D.descent.system (op D.descent.base) W₀).op.obj
        k).unop) := fun k ↦
    EventualLimit.isAffine_preimageDiagram_obj D.descent.system (op D.descent.base) hW₀ k.unop
  (isColimitOfPreserves Scheme.Γ
    (EventualLimit.isLimitPreimageCone D.descent.system D.descent.limitCone D.descent.isLimit
      (op D.descent.base) W₀).op).whiskerEquivalence D.laterIndexEquivOver

/-- The structure map `R₀ ⟶ R`. -/
def baseRingLimitUnit : Γ(W₀.toScheme, ⊤) ⟶ (D.baseRingCocone W₀).pt :=
  (D.descent.limitCone.π.app (op D.descent.base) ∣_ W₀).appTop

/-- The composite `R₀ ⟶ Rᵢ ⟶ R` is the structure map `R₀ ⟶ R`. -/
theorem baseRingUnit_comp_baseRingCocone_ι (i : D.LaterIndex) :
    (D.baseRingUnit W₀).app i ≫ (D.baseRingCocone W₀).ι.app i = D.baseRingLimitUnit W₀ :=
  congrArg Scheme.Hom.appTop (D.baseProjectionPreimage_comp_morphismRestrict W₀ i)

/-! ### The system of rings as a diagram of `R₀`-algebras -/

/-- The diagram `i ↦ Rᵢ` of rings under `R₀`. -/
def baseRingUnder : D.LaterIndex ⥤ Under Γ(W₀.toScheme, ⊤) where
  obj i := Under.mk ((D.baseRingUnit W₀).app i)
  map h := Under.homMk ((D.baseRingDiagram W₀).map h)
    (by simpa using ((D.baseRingUnit W₀).naturality h).symm)
  map_id i := Under.UnderMorphism.ext ((D.baseRingDiagram W₀).map_id i)
  map_comp h h' := Under.UnderMorphism.ext ((D.baseRingDiagram W₀).map_comp h h')

/-- The cocone on `i ↦ Rᵢ` with vertex `R`, as rings under `R₀`. -/
def baseRingUnderCocone : Cocone (D.baseRingUnder W₀) where
  pt := Under.mk (D.baseRingLimitUnit W₀)
  ι :=
  { app i := Under.homMk ((D.baseRingCocone W₀).ι.app i)
      (D.baseRingUnit_comp_baseRingCocone_ι W₀ i)
    naturality _ _ h := Under.UnderMorphism.ext
      (((D.baseRingCocone W₀).w h).trans (Category.comp_id _).symm) }

/-- If the maps `Rᵢ ⟶ T` of a cocone all restrict to `t : R₀ ⟶ T`, so does the induced map
`R ⟶ T`. -/
theorem baseRingLimitUnit_comp_desc (hW₀ : IsAffineOpen W₀) (s : Cocone (D.baseRingDiagram W₀))
    (t : Γ(W₀.toScheme, ⊤) ⟶ s.pt)
    (ht : ∀ i : D.LaterIndex, (D.baseRingUnit W₀).app i ≫ s.ι.app i = t) :
    D.baseRingLimitUnit W₀ ≫ (D.isColimitBaseRingCocone W₀ hW₀).desc s = t := by
  obtain ⟨i₀⟩ := D.nonempty_laterIndex
  rw [← D.baseRingUnit_comp_baseRingCocone_ι W₀ i₀, Category.assoc,
    (D.isColimitBaseRingCocone W₀ hW₀).fac s i₀, ht i₀]

/-- **`R = colim Rᵢ`**, as rings under `R₀`. -/
def isColimitBaseRingUnderCocone (hW₀ : IsAffineOpen W₀) :
    IsColimit (D.baseRingUnderCocone W₀) where
  desc s := Under.homMk
    ((D.isColimitBaseRingCocone W₀ hW₀).desc
      (((Under.forget Γ(W₀.toScheme, ⊤)).mapCocone s : Cocone (D.baseRingDiagram W₀))))
    (D.baseRingLimitUnit_comp_desc W₀ hW₀
      ((Under.forget Γ(W₀.toScheme, ⊤)).mapCocone s : Cocone (D.baseRingDiagram W₀))
      s.pt.hom fun i ↦ Under.w (s.ι.app i))
  fac s i := Under.UnderMorphism.ext
    ((D.isColimitBaseRingCocone W₀ hW₀).fac
      ((Under.forget Γ(W₀.toScheme, ⊤)).mapCocone s : Cocone (D.baseRingDiagram W₀)) i)
  uniq s m hm := Under.UnderMorphism.ext
    ((D.isColimitBaseRingCocone W₀ hW₀).uniq
      ((Under.forget Γ(W₀.toScheme, ⊤)).mapCocone s : Cocone (D.baseRingDiagram W₀))
      m.right fun i ↦ congrArg Under.Hom.right (hm i))

/-- The diagram `i ↦ Rᵢ` of `R₀`-algebras. -/
def baseRingAlgDiagram : D.LaterIndex ⥤ CommAlgCat.{u} Γ(W₀.toScheme, ⊤) :=
  D.baseRingUnder W₀ ⋙ (commAlgCatEquivUnder Γ(W₀.toScheme, ⊤)).inverse

/-- The cocone on `i ↦ Rᵢ` with vertex `R`, as `R₀`-algebras. -/
def baseRingAlgCocone : Cocone (D.baseRingAlgDiagram W₀) :=
  (commAlgCatEquivUnder Γ(W₀.toScheme, ⊤)).inverse.mapCocone
    (D.baseRingUnderCocone W₀)

/-- **`R = colim Rᵢ`**, as `R₀`-algebras. -/
def isColimitBaseRingAlgCocone (hW₀ : IsAffineOpen W₀) :
    IsColimit (D.baseRingAlgCocone W₀) :=
  isColimitOfPreserves _ (D.isColimitBaseRingUnderCocone W₀ hW₀)

/-! ### The stages over an affine open of the fixed stage lying over `W₀` -/

variable (V₀ : D.X₀.left.Opens) (hV₀ : IsAffineOpen V₀) (hVW : V₀ ≤ D.X₀.hom ⁻¹ᵁ W₀)

/-- The preimage `gᵢ⁻¹(W₀)` is the fibre product `Sᵢ ×_{S₀} W₀`. -/
theorem isPullback_preimage_baseMap (i : D.LaterIndex) :
    IsPullback (D.baseMap i ⁻¹ᵁ W₀).ι (D.baseMap i ∣_ W₀) (D.baseMap i) W₀.ι :=
  (isPullback_morphismRestrict (D.baseMap i) W₀).flip

/-- The lift of a pullback `Q` of `b` and `s ≫ w` to the pullback `U` of `b` and `w` is the pullback
of `s` along `r`. -/
private theorem isPullback_lift_of_isPullback {C : Type*} [Category C] {Q U V W T S : C}
    {ι : U ⟶ T} {r : U ⟶ W} {b : T ⟶ S} {w : W ⟶ S} (H : IsPullback ι r b w) {h : Q ⟶ T}
    {k : Q ⟶ V} {s : V ⟶ W} (pb : IsPullback h k b (s ≫ w)) :
    IsPullback (H.lift h (k ≫ s) (by simpa using pb.w)) k r s :=
  .of_right (by rwa [H.lift_fst]) (H.lift_snd _ _ _) H

/-- The morphism `Vᵢ ⟶ gᵢ⁻¹(W₀)` with components `Vᵢ ⟶ Sᵢ` and `Vᵢ ⟶ V₀ ⟶ W₀`. -/
def restrictToBasePreimage (i : D.LaterIndex) :
    (D.restrict V₀ hV₀.isCompact).schemeAt i ⟶ (D.baseMap i ⁻¹ᵁ W₀ : _).toScheme :=
  (D.isPullback_preimage_baseMap W₀ i).lift
    (pullback.snd (V₀.ι ≫ D.X₀.hom) (D.baseMap i))
    ((D.restrict V₀ hV₀.isCompact).toFixedStage i ≫ D.X₀.hom.resLE W₀ V₀ hVW)
    (by rw [Category.assoc, Scheme.Hom.resLE_comp_ι]; exact pullback.condition.symm)

/-- The composite `Vᵢ ⟶ gᵢ⁻¹(W₀) ⟶ Sᵢ` is the projection `Vᵢ ⟶ Sᵢ`. -/
theorem restrictToBasePreimage_comp_ι (i : D.LaterIndex) :
    D.restrictToBasePreimage W₀ V₀ hV₀ hVW i ≫ (D.baseMap i ⁻¹ᵁ W₀).ι =
      pullback.snd (V₀.ι ≫ D.X₀.hom) (D.baseMap i) :=
  (D.isPullback_preimage_baseMap W₀ i).lift_fst _ _ _

/-- **`Vᵢ = gᵢ⁻¹(W₀) ×_{W₀} V₀`.** -/
theorem isPullback_restrictToBasePreimage (i : D.LaterIndex) :
    IsPullback (D.restrictToBasePreimage W₀ V₀ hV₀ hVW i)
      ((D.restrict V₀ hV₀.isCompact).toFixedStage i)
      (D.baseMap i ∣_ W₀) (D.X₀.hom.resLE W₀ V₀ hVW) :=
  isPullback_lift_of_isPullback _ <| by
    rw [Scheme.Hom.resLE_comp_ι]
    exact (IsPullback.of_hasPullback (V₀.ι ≫ D.X₀.hom) (D.baseMap i)).flip

/-- **`Γ(Vᵢ) = Rᵢ ⊗_{R₀} A₀`**, as a pushout of commutative rings. -/
theorem isPushout_appTop_restrictToBasePreimage (hW₀ : IsAffineOpen W₀) (i : D.LaterIndex) :
    IsPushout (D.baseMap i ∣_ W₀).appTop (D.X₀.hom.resLE W₀ V₀ hVW).appTop
      (D.restrictToBasePreimage W₀ V₀ hV₀ hVW i).appTop
      ((D.restrict V₀ hV₀.isCompact).toFixedStage i).appTop :=
  have : IsAffine W₀.toScheme := hW₀
  have : IsAffine V₀.toScheme := hV₀
  have : IsAffine (D.baseMap i ⁻¹ᵁ W₀ : _).toScheme := D.isAffineOpen_preimage_baseMap W₀ hW₀ i
  isPushout_appTop_of_isPullback (D.isPullback_restrictToBasePreimage W₀ V₀ hV₀ hVW i)

/-! ### Naturality in the stage -/

/-- **The morphisms `Vᵢ ⟶ gᵢ⁻¹(W₀)` are compatible with the transition morphisms.** -/
theorem restrictToBasePreimage_naturality {i j : D.LaterIndex} (h : i.1 ≤ j.1) :
    D.restrictToBasePreimage W₀ V₀ hV₀ hVW j ≫ D.basePreimageTransition W₀ h =
      (D.restrict V₀ hV₀.isCompact).transition h ≫ D.restrictToBasePreimage W₀ V₀ hV₀ hVW i :=
  (cancel_mono (D.baseMap i ⁻¹ᵁ W₀).ι).mp <| by
    rw [Category.assoc, D.basePreimageTransition_comp_ι W₀ h, ← Category.assoc,
      D.restrictToBasePreimage_comp_ι W₀ V₀ hV₀ hVW j, Category.assoc,
      D.restrictToBasePreimage_comp_ι W₀ V₀ hV₀ hVW i]
    exact ((D.restrict V₀ hV₀.isCompact).transition_comp_snd h).symm

/-! ### The limit -/

/-- The preimage `g⁻¹(W₀)` is the fibre product `S ×_{S₀} W₀`. -/
theorem isPullback_preimage_baseProjection :
    IsPullback (D.descent.limitCone.π.app (op D.descent.base) ⁻¹ᵁ W₀).ι
      (D.descent.limitCone.π.app (op D.descent.base) ∣_ W₀)
      (D.descent.limitCone.π.app (op D.descent.base)) W₀.ι :=
  (isPullback_morphismRestrict (D.descent.limitCone.π.app (op D.descent.base)) W₀).flip

/-- The morphism `V ⟶ g⁻¹(W₀)` with components `V ⟶ S` and `V ⟶ V₀ ⟶ W₀`. -/
def restrictToBasePreimageLimit :
    (D.restrict V₀ hV₀.isCompact).limitScheme ⟶
      (D.descent.limitCone.π.app (op D.descent.base) ⁻¹ᵁ W₀ : _).toScheme :=
  (D.isPullback_preimage_baseProjection W₀).lift
    (pullback.snd (V₀.ι ≫ D.X₀.hom) (D.descent.limitCone.π.app (op D.descent.base)))
    ((D.restrict V₀ hV₀.isCompact).limitToFixedStage ≫ D.X₀.hom.resLE W₀ V₀ hVW)
    (by rw [Category.assoc, Scheme.Hom.resLE_comp_ι]; exact pullback.condition.symm)

/-- The composite `V ⟶ g⁻¹(W₀) ⟶ S` is the projection `V ⟶ S`. -/
theorem restrictToBasePreimageLimit_comp_ι :
    D.restrictToBasePreimageLimit W₀ V₀ hV₀ hVW ≫
        (D.descent.limitCone.π.app (op D.descent.base) ⁻¹ᵁ W₀).ι =
      pullback.snd (V₀.ι ≫ D.X₀.hom) (D.descent.limitCone.π.app (op D.descent.base)) :=
  (D.isPullback_preimage_baseProjection W₀).lift_fst _ _ _

/-- **`V = g⁻¹(W₀) ×_{W₀} V₀`.** -/
theorem isPullback_restrictToBasePreimageLimit :
    IsPullback (D.restrictToBasePreimageLimit W₀ V₀ hV₀ hVW)
      (D.restrict V₀ hV₀.isCompact).limitToFixedStage
      (D.descent.limitCone.π.app (op D.descent.base) ∣_ W₀)
      (D.X₀.hom.resLE W₀ V₀ hVW) :=
  isPullback_lift_of_isPullback _ <| by
    rw [Scheme.Hom.resLE_comp_ι]
    exact (IsPullback.of_hasPullback (V₀.ι ≫ D.X₀.hom)
      (D.descent.limitCone.π.app (op D.descent.base))).flip

/-- **`Γ(V) = R ⊗_{R₀} A₀`**, as a pushout of commutative rings. -/
theorem isPushout_appTop_restrictToBasePreimageLimit (hW₀ : IsAffineOpen W₀) :
    IsPushout (D.descent.limitCone.π.app (op D.descent.base) ∣_ W₀).appTop
      (D.X₀.hom.resLE W₀ V₀ hVW).appTop
      (D.restrictToBasePreimageLimit W₀ V₀ hV₀ hVW).appTop
      ((D.restrict V₀ hV₀.isCompact).limitToFixedStage).appTop :=
  have : IsAffine W₀.toScheme := hW₀
  have : IsAffine V₀.toScheme := hV₀
  have : IsAffine (D.descent.limitCone.π.app (op D.descent.base) ⁻¹ᵁ W₀ : _).toScheme :=
    D.isAffineOpen_preimage_baseProjection W₀ hW₀
  isPushout_appTop_of_isPullback (D.isPullback_restrictToBasePreimageLimit W₀ V₀ hV₀ hVW)

/-- **The composites `V ⟶ g⁻¹(W₀) ⟶ gᵢ⁻¹(W₀)` and `V ⟶ Vᵢ ⟶ gᵢ⁻¹(W₀)` agree.** -/
theorem restrictToBasePreimageLimit_comp_baseProjectionPreimage (i : D.LaterIndex) :
    D.restrictToBasePreimageLimit W₀ V₀ hV₀ hVW ≫ D.baseProjectionPreimage W₀ i =
      (D.restrict V₀ hV₀.isCompact).projection i ≫ D.restrictToBasePreimage W₀ V₀ hV₀ hVW i :=
  (cancel_mono (D.baseMap i ⁻¹ᵁ W₀).ι).mp <| by
    rw [Category.assoc, D.baseProjectionPreimage_comp_ι W₀ i, ← Category.assoc,
      D.restrictToBasePreimageLimit_comp_ι W₀ V₀ hV₀ hVW, Category.assoc,
      D.restrictToBasePreimage_comp_ι W₀ V₀ hV₀ hVW i]
    exact ((D.restrict V₀ hV₀.isCompact).projection_comp_snd i).symm

/-! ### `R₀ ⟶ A₀` is flat of finite presentation -/

/-- The morphism `V₀ ⟶ W₀` induced by `X₀ ⟶ S₀` is flat. -/
theorem flat_resLE_X₀_hom : Flat (D.X₀.hom.resLE W₀ V₀ hVW) :=
  have := D.flat
  inferInstance

/-- The morphism `V₀ ⟶ W₀` induced by `X₀ ⟶ S₀` is locally of finite presentation. -/
theorem locallyOfFinitePresentation_resLE_X₀_hom :
    LocallyOfFinitePresentation (D.X₀.hom.resLE W₀ V₀ hVW) :=
  have := D.finitePresentation.locallyOfFinitePresentation
  inferInstance

/-- **The ring map `R₀ ⟶ A₀` is flat.** -/
theorem ringHomFlat_appTop_resLE (hW₀ : IsAffineOpen W₀) (hV₀ : IsAffineOpen V₀) :
    ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.Flat :=
  have : IsAffine W₀.toScheme := hW₀
  have : IsAffine V₀.toScheme := hV₀
  HasRingHomProperty.appTop (P := @Flat) _ (D.flat_resLE_X₀_hom W₀ V₀ hVW)

/-- **The ring map `R₀ ⟶ A₀` is of finite presentation.** -/
theorem ringHomFinitePresentation_appTop_resLE (hW₀ : IsAffineOpen W₀) (hV₀ : IsAffineOpen V₀) :
    ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.FinitePresentation :=
  have : IsAffine W₀.toScheme := hW₀
  have : IsAffine V₀.toScheme := hV₀
  HasRingHomProperty.appTop (P := @LocallyOfFinitePresentation) _
    (D.locallyOfFinitePresentation_resLE_X₀_hom W₀ V₀ hVW)

/-- **`A₀` is a flat `R₀`-module.** -/
theorem moduleFlat_appTop_resLE (hW₀ : IsAffineOpen W₀) (hV₀ : IsAffineOpen V₀) :
    letI : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
      ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
    Module.Flat Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
  D.ringHomFlat_appTop_resLE W₀ V₀ hVW hW₀ hV₀

/-- **`A₀` is an `R₀`-algebra of finite presentation.** -/
theorem algebraFinitePresentation_appTop_resLE (hW₀ : IsAffineOpen W₀) (hV₀ : IsAffineOpen V₀) :
    letI : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
      ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
    Algebra.FinitePresentation Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
  D.ringHomFinitePresentation_appTop_resLE W₀ V₀ hVW hW₀ hV₀

/-! ### Tensor products -/

/-- The isomorphism `Γ(gᵢ⁻¹(W₀)) ⊗_{R₀} A₀ ≅ Γ(Vᵢ)` of rings. -/
def tensorProductIsoSections (hW₀ : IsAffineOpen W₀) (i : D.LaterIndex) :
    letI : Algebra Γ(W₀.toScheme, ⊤) Γ((D.baseMap i ⁻¹ᵁ W₀ : _).toScheme, ⊤) :=
      ((D.baseMap i ∣_ W₀).appTop).hom.toAlgebra
    letI : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
      ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
    CommRingCat.of (Γ((D.baseMap i ⁻¹ᵁ W₀ : _).toScheme, ⊤) ⊗[Γ(W₀.toScheme, ⊤)]
        Γ(V₀.toScheme, ⊤)) ≅
      Γ((D.restrict V₀ hV₀.isCompact).schemeAt i, ⊤) :=
  let : Algebra Γ(W₀.toScheme, ⊤) Γ((D.baseMap i ⁻¹ᵁ W₀ : _).toScheme, ⊤) :=
    ((D.baseMap i ∣_ W₀).appTop).hom.toAlgebra
  let : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
  (CommRingCat.isPushout_tensorProduct Γ(W₀.toScheme, ⊤)
      Γ((D.baseMap i ⁻¹ᵁ W₀ : _).toScheme, ⊤) Γ(V₀.toScheme, ⊤)).isoIsPushout _ _
    (D.isPushout_appTop_restrictToBasePreimage W₀ V₀ hV₀ hVW hW₀ i)

/-- The isomorphism `Γ(g⁻¹(W₀)) ⊗_{R₀} A₀ ≅ Γ(V)` of rings. -/
def tensorProductIsoSectionsLimit (hW₀ : IsAffineOpen W₀) :
    letI : Algebra Γ(W₀.toScheme, ⊤)
        Γ((D.descent.limitCone.π.app (op D.descent.base) ⁻¹ᵁ W₀ : _).toScheme, ⊤) :=
      ((D.descent.limitCone.π.app (op D.descent.base) ∣_ W₀).appTop).hom.toAlgebra
    letI : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
      ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
    CommRingCat.of (Γ((D.descent.limitCone.π.app (op D.descent.base) ⁻¹ᵁ W₀ : _).toScheme, ⊤) ⊗[
        Γ(W₀.toScheme, ⊤)] Γ(V₀.toScheme, ⊤)) ≅
      Γ((D.restrict V₀ hV₀.isCompact).limitScheme, ⊤) :=
  let : Algebra Γ(W₀.toScheme, ⊤)
      Γ((D.descent.limitCone.π.app (op D.descent.base) ⁻¹ᵁ W₀ : _).toScheme, ⊤) :=
    ((D.descent.limitCone.π.app (op D.descent.base) ∣_ W₀).appTop).hom.toAlgebra
  let : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
  (CommRingCat.isPushout_tensorProduct Γ(W₀.toScheme, ⊤)
      Γ((D.descent.limitCone.π.app (op D.descent.base) ⁻¹ᵁ W₀ : _).toScheme, ⊤)
      Γ(V₀.toScheme, ⊤)).isoIsPushout _ _
    (D.isPushout_appTop_restrictToBasePreimageLimit W₀ V₀ hV₀ hVW hW₀)

/-- **`Rᵢ ⊗_{R₀} A₀ ≅ Γ(Vᵢ)`**, for the `i`-th algebra of the diagram of `R₀`-algebras `Rᵢ` and the
`R₀`-algebra `A₀ = Γ(V₀)`. -/
def stageAlgebraIsoSections (hW₀ : IsAffineOpen W₀) (i : D.LaterIndex) :
    letI : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
      ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
    CommRingCat.of
        (PseudoCoherence.stageAlgebra (D.baseRingAlgDiagram W₀)
          Γ(V₀.toScheme, ⊤) i) ≅
      Γ((D.restrict V₀ hV₀.isCompact).schemeAt i, ⊤) :=
  let : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
  D.tensorProductIsoSections W₀ V₀ hV₀ hVW hW₀ i

/-- **`R ⊗_{R₀} A₀ ≅ Γ(V)`**, for the vertex `R` of the cocone of `R₀`-algebras and the `R₀`-algebra
`A₀ = Γ(V₀)`. -/
def limitAlgebraIsoSections (hW₀ : IsAffineOpen W₀) :
    letI : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
      ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
    CommRingCat.of ((D.baseRingAlgCocone W₀).pt ⊗[Γ(W₀.toScheme, ⊤)] Γ(V₀.toScheme, ⊤)) ≅
      Γ((D.restrict V₀ hV₀.isCompact).limitScheme, ⊤) :=
  let : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
  D.tensorProductIsoSectionsLimit W₀ V₀ hV₀ hVW hW₀

end AlgebraicGeometry.RelativeDescentSituation

end
