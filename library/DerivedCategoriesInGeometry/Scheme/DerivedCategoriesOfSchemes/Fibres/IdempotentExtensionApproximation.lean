/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Fibres/IdempotentExtensionApproximation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings, proofs.
-/
module

public import AlgebraicSpaceTheory.SimplicialSpaces.Sites.Simplicial.ExtChangeOfUniverse
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.CommutativeAlgebra.Noetherian.ULift
public import Preliminaries.SheavesOfModules.InternalHomCoherent.LocalKernel
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.Fibres.SectionsFromFibre
public import SchemeTheory.CohomologyOfSchemes.ProperLimitStage.NoetherianChow
public import SchemeTheory.CohomologyOfSchemes.StalkFormalFunctionsComparison
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.LimitsOfSchemes.AffineNoetherianApproximation
public import SchemeTheory.LimitsOfSchemes.Descending.ResidueField
public import SchemeTheory.LimitsOfSchemes.FiniteTypeApproximation.MapToFiniteType
public import SchemeTheory.LimitsOfSchemes.MorphismDescentGlue
public import SchemeTheory.LimitsOfSchemes.ProperLimitOfFiniteTypeOverZ
public import SchemeTheory.MoreOnFlatness.SubschemeLimitQcqs
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.FinitePresentationOpenImmersion
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.FiniteSet

/-!
# Extending an idempotent from a fibre to a neighbourhood

Let `f : X ⟶ S` be a proper morphism and `s` a point of `S`.  Every idempotent of `Γ(X_s, 𝒪)` is the
restriction of a section of `𝒪_X` over `f⁻¹(U)`, for some open neighbourhood `U` of `s`
([Stacks, Tag 0G7X]).  For `S` locally Noetherian this follows from the theorem on formal functions.
In general `S` may be taken affine; then `f` is a limit of proper morphisms of schemes of finite
type over `ℤ` ([Stacks, Tag 0A0P]), the fibre `X_s` is the limit of their fibres, and the idempotent
comes from one of them.

## Main results

* `DCAG.AlgebraicGeometry.Fibres.isAffineHom_pullback_map`: the morphism of pullbacks induced by an
  affine morphism of cospans is affine.
* `DCAG.AlgebraicGeometry.Fibres.extendsOverNeighbourhood_of_commSq`: the extension property passes
  along a commutative square.
* `DCAG.AlgebraicGeometry.Fibres.extendsOverNeighbourhood_of_isPullback`: it is local on the base.
* `DCAG.AlgebraicGeometry.Fibres.extendsOverNeighbourhood_of_isProper`: it holds for the idempotents
  on the fibres of a proper morphism.

## Implementation notes

The morphisms `stageIncl`, `stageRes`, `limIncl` and `limRes` are the projections of the fibres with
types given by the diagrams of fibres and of residue fields.  Terms whose types mention a fibre both
as a pullback and as a value of the diagram cannot be rewritten.

## References

* [Stacks Project, Tag 0G7X](https://stacks.math.columbia.edu/tag/0G7X)
* [Stacks Project, Tag 0A0P](https://stacks.math.columbia.edu/tag/0A0P)
* [Stacks Project, Tag 0CUG](https://stacks.math.columbia.edu/tag/0CUG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace DCAG.AlgebraicGeometry.Fibres

/-! ### Affine morphisms of pullbacks -/

/-- **The morphism of pullbacks induced by a morphism of cospans is affine** if its three components
are. -/
lemma isAffineHom_pullback_map {X Y S X' Y' S' : Scheme.{u}}
    (f : X ⟶ S) (g : Y ⟶ S) (f' : X' ⟶ S') (g' : Y' ⟶ S')
    (i₁ : X ⟶ X') (i₂ : Y ⟶ Y') (i₃ : S ⟶ S')
    (e₁ : f ≫ i₃ = i₁ ≫ f') (e₂ : g ≫ i₃ = i₂ ≫ g')
    [IsAffineHom i₁] [IsAffineHom i₂] [IsAffineHom i₃] :
    IsAffineHom (pullback.map f g f' g' i₁ i₂ i₃ e₁ e₂) := by
  let : MorphismProperty.IsStableUnderComposition (@IsAffineHom.{u}) :=
    ⟨fun _ _ hf hg ↦ by
      let := hf
      let := hg
      infer_instance⟩
  have key : pullback.map f g f' g' i₁ i₂ i₃ e₁ e₂ =
      pullback.map f g (f ≫ i₃) (g ≫ i₃) (𝟙 X) (𝟙 Y) i₃ (by simp) (by simp) ≫
        pullback.map (f ≫ i₃) (g ≫ i₃) f' g' i₁ i₂ (𝟙 S')
          (by simp [e₁]) (by simp [e₂]) := by
    apply pullback.hom_ext <;> simp
  have h₁ : IsAffineHom (pullback.map f g (f ≫ i₃) (g ≫ i₃) (𝟙 X) (𝟙 Y) i₃
      (by simp) (by simp)) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom.{u})
      (pullback_map_diagonal_isPullback f g i₃) inferInstance
  have h₂ : IsAffineHom (pullback.map (f ≫ i₃) (g ≫ i₃) f' g' i₁ i₂ (𝟙 S')
      (by simp [e₁]) (by simp [e₂])) :=
    MorphismProperty.pullbackMap (P := @IsAffineHom.{u}) ‹IsAffineHom i₁› ‹IsAffineHom i₂› e₁ e₂
  rw [key]
  infer_instance

/-! ### The components of a limit cone of arrows -/

section ArrowCone

/-- The commuting square of a morphism of arrows, precomposed with a map into its source. -/
private lemma comp_arrow_w {C : Type*} [Category C] {A B : Arrow C} (φ : A ⟶ B) {T : C}
    (a : T ⟶ A.left) : (a ≫ φ.left) ≫ B.hom = (a ≫ A.hom) ≫ φ.right := by
  rw [Category.assoc, Arrow.w, Category.assoc]

variable {J : Type*} [Category J] (D : J ⥤ Arrow Scheme.{u})

/-- The cone of arrows given by a cone on the diagram of sources, with the identity as apex. -/
private def leftAuxCone (t : Cone (D ⋙ Arrow.leftFunc)) : Cone D where
  pt := Arrow.mk (𝟙 t.pt)
  π :=
    { app := fun j ↦
        { left := t.π.app j
          right := t.π.app j ≫ (D.obj j).hom
          w := (Category.id_comp _).symm }
      naturality := fun i j g ↦ by
        have hl : t.π.app i ≫ (D.map g).left = t.π.app j := t.w g
        refine CommaMorphism.ext ?_ ?_
        · change 𝟙 t.pt ≫ t.π.app j = t.π.app i ≫ (D.map g).left
          rw [Category.id_comp]
          exact hl.symm
        · exact (Category.id_comp _).trans
            ((congrArg (fun z ↦ z ≫ (D.obj j).hom) hl).symm.trans
              (comp_arrow_w (D.map g) (t.π.app i))) }

/-- The cone of arrows given by a cone on the diagram of targets, whose apex is an arrow out of the
initial scheme. -/
private def rightAuxCone (t : Cone (D ⋙ Arrow.rightFunc)) : Cone D where
  pt := Arrow.mk (initial.to t.pt)
  π :=
    { app := fun j ↦
        { left := initial.to (D.obj j).left
          right := t.π.app j
          w := initialIsInitial.hom_ext _ _ }
      naturality := fun i j g ↦ by
        have hr : t.π.app i ≫ (D.map g).right = t.π.app j := t.w g
        refine CommaMorphism.ext (initialIsInitial.hom_ext _ _) ?_
        change 𝟙 t.pt ≫ t.π.app j = t.π.app i ≫ (D.map g).right
        rw [Category.id_comp]
        exact hr.symm }

/-- **The sources of a limit cone of arrows form a limit cone.** -/
private def isLimitLeftFuncMapCone (c : Cone D) (hc : IsLimit c) :
    IsLimit (Arrow.leftFunc.mapCone c) where
  lift t := (hc.lift (leftAuxCone D t)).left
  fac t j := congrArg CommaMorphism.left (hc.fac (leftAuxCone D t) j)
  uniq t m hm := by
    let M : Arrow.mk (𝟙 t.pt) ⟶ c.pt :=
      Arrow.homMk m (m ≫ c.pt.hom) (Category.id_comp _).symm
    have hM : ∀ j, M ≫ c.π.app j = (leftAuxCone D t).π.app j := by
      intro j
      have hmj : m ≫ (c.π.app j).left = t.π.app j := hm j
      refine CommaMorphism.ext hmj ?_
      change (m ≫ c.pt.hom) ≫ (c.π.app j).right = t.π.app j ≫ (D.obj j).hom
      exact (comp_arrow_w (c.π.app j) m).symm.trans
        (congrArg (fun z ↦ z ≫ (D.obj j).hom) hmj)
    exact congrArg CommaMorphism.left (hc.uniq (leftAuxCone D t) M hM)

/-- **The targets of a limit cone of arrows form a limit cone.** -/
private def isLimitRightFuncMapCone (c : Cone D) (hc : IsLimit c) :
    IsLimit (Arrow.rightFunc.mapCone c) where
  lift t := (hc.lift (rightAuxCone D t)).right
  fac t j := congrArg CommaMorphism.right (hc.fac (rightAuxCone D t) j)
  uniq t m hm := by
    let M : Arrow.mk (initial.to t.pt) ⟶ c.pt :=
      Arrow.homMk (initial.to c.pt.left) m (initialIsInitial.hom_ext _ _)
    have hM : ∀ j, M ≫ c.π.app j = (rightAuxCone D t).π.app j := fun j ↦
      CommaMorphism.ext (initialIsInitial.hom_ext _ _) (hm j)
    exact congrArg CommaMorphism.right (hc.uniq (rightAuxCone D t) M hM)

end ArrowCone

/-! ### Colimits of rings as limits in the opposite category -/

section LeftOp

variable {K : Type*} [Category K] (G : Kᵒᵖ ⥤ CommRingCat.{u})

/-- The cone on the opposite diagram given by a cocone on a diagram of rings. -/
private def coconeRightOp (d : Cocone G) : Cone G.rightOp where
  pt := op d.pt
  π :=
    { app := fun k ↦ (d.ι.app (op k)).op
      naturality := fun i j g ↦ by
        have h : G.map g.op ≫ d.ι.app (op i) = d.ι.app (op j) := d.w g.op
        simp only [Functor.const_obj_map, Functor.rightOp_map, ← op_comp, h]
        exact Category.id_comp _ }

/-- The cocone on a diagram of rings given by a cone on the opposite diagram. -/
private def coneUnop (t : Cone G.rightOp) : Cocone G where
  pt := t.pt.unop
  ι :=
    { app := fun k ↦ (t.π.app k.unop).unop
      naturality := fun i j g ↦ by
        simpa using congrArg Quiver.Hom.unop (t.w g.unop) }

/-- **A colimit of rings is a limit in the opposite category.** -/
private def coconeRightOpIsLimit {d : Cocone G} (hd : IsColimit d) :
    IsLimit (coconeRightOp G d) where
  lift t := (hd.desc (coneUnop G t)).op
  fac t k := Quiver.Hom.unop_inj (by simp [coconeRightOp, coneUnop])
  uniq t m hm := Quiver.Hom.unop_inj
    (hd.uniq (coneUnop G t) m.unop fun k ↦ congrArg Quiver.Hom.unop (hm k.unop))

end LeftOp

/-! ### The residue fields of the images of a point of a limit -/

section Residue

variable {J : Type u} [Category.{u} J] (D : J ⥤ Scheme.{u}) (c : Cone D) (s : c.pt)

/-- The morphism `κ(sⱼ) ⟶ κ(sᵢ)` of the residue fields at the images of a point `s` of the limit. -/
private def residueTransition {i j : J} (g : i ⟶ j) :
    (D.obj j).residueField (c.π.app j s) ⟶ (D.obj i).residueField (c.π.app i s) :=
  ((D.obj j).residueFieldCongr (by
    symm
    change (c.π.app i ≫ D.map g) s = _
    rw [c.w g])).hom ≫ (D.map g).residueFieldMap (c.π.app i s)

private lemma residueTransition_comp {i j : J} (g : i ⟶ j) :
    residueTransition D c s g ≫ (c.π.app i).residueFieldMap s =
      (c.π.app j).residueFieldMap s := by
  unfold residueTransition
  rw [Category.assoc, ← Scheme.residueFieldMap_comp]
  exact (Scheme.Hom.residueFieldMap_congr (c.w g).symm s).symm

/-- The diagram of the residue fields at the images of a point of the limit. -/
private def residueDiagram : Jᵒᵖ ⥤ CommRingCat.{u} where
  obj i := (D.obj i.unop).residueField (c.π.app i.unop s)
  map g := residueTransition D c s g.unop
  map_id i := by
    have : Mono ((c.π.app i.unop).residueFieldMap s) :=
      ConcreteCategory.mono_of_injective _ (RingHom.injective _)
    apply (cancel_mono ((c.π.app i.unop).residueFieldMap s)).mp
    rw [residueTransition_comp, Category.id_comp]
  map_comp {i j k} g h := by
    have : Mono ((c.π.app k.unop).residueFieldMap s) :=
      ConcreteCategory.mono_of_injective _ (RingHom.injective _)
    apply (cancel_mono ((c.π.app k.unop).residueFieldMap s)).mp
    rw [Category.assoc, residueTransition_comp, residueTransition_comp, residueTransition_comp]

/-- The cocone of the residue fields at the images of a point `s`, with apex `κ(s)`. -/
private def residueCocone : Cocone (residueDiagram D c s) where
  pt := c.pt.residueField s
  ι :=
    { app := fun i ↦ (c.π.app i.unop).residueFieldMap s
      naturality := fun _ _ g ↦ by
        change residueTransition D c s g.unop ≫ _ = _ ≫ 𝟙 _
        rw [Category.comp_id]
        exact residueTransition_comp D c s g.unop }

/-- **The residue field at a point of the limit is the colimit of the residue fields at its images**
([Stacks, Tag 0CUG]). -/
private def residueCoconeIsColimit [IsCofiltered J]
    [∀ {i j : J} (g : i ⟶ j), IsAffineHom (D.map g)] (hc : IsLimit c) :
    IsColimit (residueCocone D c s) := by
  have H := AlgebraicGeometry.residueField_isColimit D c hc s (residueDiagram D c s)
    (fun _ ↦ Iso.refl _) (by intros; simp [residueDiagram, residueTransition])
  refine { desc := ?_, fac := ?_, uniq := ?_ }
  · intro t
    exact (H t.pt (fun i ↦ t.ι.app (op i)) (fun g ↦ t.w g.op)).choose
  · intro t i
    exact (H t.pt (fun i ↦ t.ι.app (op i)) (fun g ↦ t.w g.op)).choose_spec.1 i.unop
  · intro t m hm
    refine (H t.pt (fun i ↦ t.ι.app (op i)) (fun g ↦ t.w g.op)).choose_spec.2 m fun i ↦ ?_
    simp only [Iso.refl_hom]
    exact hm (op i)

/-- The diagram of the spectra of the residue fields at the images of a point of the limit. -/
private def residueSpecDiagram : J ⥤ Scheme.{u} :=
  (residueDiagram D c s).rightOp ⋙ Scheme.Spec

/-- The cone of the spectra of the residue fields at the images of a point `s`, with apex
`Spec κ(s)`. -/
private def residueSpecCone : Cone (residueSpecDiagram D c s) :=
  Scheme.Spec.mapCone (coconeRightOp (residueDiagram D c s) (residueCocone D c s))

/-- **The spectrum of the residue field at a point of the limit is the limit of the spectra of the
residue fields at its images.** -/
private def residueSpecConeIsLimit [IsCofiltered J]
    [∀ {i j : J} (g : i ⟶ j), IsAffineHom (D.map g)] (hc : IsLimit c) :
    IsLimit (residueSpecCone D c s) :=
  isLimitOfPreserves Scheme.Spec
    (coconeRightOpIsLimit (residueDiagram D c s) (residueCoconeIsColimit D c s hc))

private lemma residueTransition_id (j : J) : residueTransition D c s (𝟙 j) = 𝟙 _ :=
  (residueDiagram D c s).map_id (op j)

private lemma residueTransition_comp_comp {i j k : J} (g : i ⟶ j) (h : j ⟶ k) :
    residueTransition D c s (g ≫ h) =
      residueTransition D c s h ≫ residueTransition D c s g :=
  (residueDiagram D c s).map_comp h.op g.op

private lemma specMap_residueTransition {i j : J} (g : i ⟶ j) :
    Spec.map (residueTransition D c s g) ≫
        (D.obj j).fromSpecResidueField (c.π.app j s) =
      (D.obj i).fromSpecResidueField (c.π.app i s) ≫ D.map g := by
  simp only [residueTransition, Spec.map_comp, Category.assoc,
    Scheme.residueFieldCongr_fromSpecResidueField,
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]

end Residue

/-! ### The fibre of a limit is the limit of the fibres -/

section Fiber

variable {J : Type u} [Category.{u} J] {A B : J ⥤ Scheme.{u}}

/-- The fibre of `φⱼ : Aⱼ ⟶ Bⱼ` at the image of `s`. -/
private abbrev fiberObj (φ : A ⟶ B) (cB : Cone B) (s : cB.pt) (j : J) : Scheme.{u} :=
  pullback (φ.app j) ((B.obj j).fromSpecResidueField (cB.π.app j s))

variable (φ : A ⟶ B) (cB : Cone B) (s : cB.pt)

/-- The inclusion of the fibre of `φⱼ` into `Aⱼ`. -/
private abbrev fiberIncl (j : J) : fiberObj φ cB s j ⟶ A.obj j := pullback.fst _ _

/-- The structure morphism of the fibre of `φⱼ` over the residue field. -/
private abbrev fiberToRes (j : J) :
    fiberObj φ cB s j ⟶ Spec ((B.obj j).residueField (cB.π.app j s)) := pullback.snd _ _

/-- The transition morphism of the diagram of fibres. -/
private def fiberMap {i j : J} (g : i ⟶ j) : fiberObj φ cB s i ⟶ fiberObj φ cB s j :=
  pullback.map _ _ _ _ (A.map g) (Spec.map (residueTransition B cB s g)) (B.map g)
    (φ.naturality g).symm (specMap_residueTransition B cB s g).symm

private lemma fiberMap_fst {i j : J} (g : i ⟶ j) :
    fiberMap φ cB s g ≫ fiberIncl φ cB s j = fiberIncl φ cB s i ≫ A.map g :=
  pullback.lift_fst _ _ _

private lemma fiberMap_snd {i j : J} (g : i ⟶ j) :
    fiberMap φ cB s g ≫ fiberToRes φ cB s j =
      fiberToRes φ cB s i ≫ Spec.map (residueTransition B cB s g) :=
  pullback.lift_snd _ _ _

private lemma fiberMap_id (j : J) : fiberMap φ cB s (𝟙 j) = 𝟙 (fiberObj φ cB s j) := by
  refine pullback.hom_ext ?_ ?_
  · rw [fiberMap_fst, Category.id_comp, A.map_id, Category.comp_id]
  · rw [fiberMap_snd, Category.id_comp, residueTransition_id B cB s, Spec.map_id,
      Category.comp_id]

private lemma fiberMap_comp {i j k : J} (g : i ⟶ j) (h : j ⟶ k) :
    fiberMap φ cB s (g ≫ h) = fiberMap φ cB s g ≫ fiberMap φ cB s h := by
  refine pullback.hom_ext ?_ ?_
  · rw [fiberMap_fst, Category.assoc, fiberMap_fst, ← Category.assoc, fiberMap_fst,
      Category.assoc, A.map_comp]
  · rw [fiberMap_snd, Category.assoc, fiberMap_snd, ← Category.assoc, fiberMap_snd,
      Category.assoc, residueTransition_comp_comp B cB s, Spec.map_comp]

/-- The diagram of the fibres of the `φⱼ` at the images of `s`. -/
private abbrev fiberDiagram : J ⥤ Scheme.{u} :=
  { obj := fiberObj φ cB s
    map := fiberMap φ cB s
    map_id := fiberMap_id φ cB s
    map_comp := fiberMap_comp φ cB s }

/-- The inclusion of the fibre of `φⱼ` into `Aⱼ`, on the diagram of fibres. -/
private abbrev stageIncl (j : J) : (fiberDiagram φ cB s).obj j ⟶ A.obj j := pullback.fst _ _

/-- The structure morphism of the fibre of `φⱼ`, from the diagram of fibres to that of the
spectra of the residue fields. -/
private abbrev stageRes (j : J) :
    (fiberDiagram φ cB s).obj j ⟶ (residueSpecDiagram B cB s).obj j := pullback.snd _ _

/-- The morphism from the spectrum of the residue field at the image of `s` to `Bⱼ`. -/
private abbrev stageFromSpec (j : J) : (residueSpecDiagram B cB s).obj j ⟶ B.obj j :=
  (B.obj j).fromSpecResidueField (cB.π.app j s)

private lemma stage_condition (j : J) :
    stageIncl φ cB s j ≫ φ.app j = stageRes φ cB s j ≫ stageFromSpec cB s j :=
  pullback.condition

private lemma stage_hom_ext {V : Scheme.{u}} {j : J} {k l : V ⟶ (fiberDiagram φ cB s).obj j}
    (h₁ : k ≫ stageIncl φ cB s j = l ≫ stageIncl φ cB s j)
    (h₂ : k ≫ stageRes φ cB s j = l ≫ stageRes φ cB s j) : k = l :=
  pullback.hom_ext h₁ h₂

/-- The morphism into the fibre of `φⱼ` given by its universal property. -/
private def stageLift {V : Scheme.{u}} {j : J} (a : V ⟶ A.obj j)
    (b : V ⟶ (residueSpecDiagram B cB s).obj j)
    (w : a ≫ φ.app j = b ≫ stageFromSpec cB s j) : V ⟶ (fiberDiagram φ cB s).obj j :=
  pullback.lift a b w

private lemma stageLift_incl {V : Scheme.{u}} {j : J} (a : V ⟶ A.obj j)
    (b : V ⟶ (residueSpecDiagram B cB s).obj j)
    (w : a ≫ φ.app j = b ≫ stageFromSpec cB s j) :
    stageLift φ cB s a b w ≫ stageIncl φ cB s j = a :=
  pullback.lift_fst _ _ _

private lemma stageLift_res {V : Scheme.{u}} {j : J} (a : V ⟶ A.obj j)
    (b : V ⟶ (residueSpecDiagram B cB s).obj j)
    (w : a ≫ φ.app j = b ≫ stageFromSpec cB s j) :
    stageLift φ cB s a b w ≫ stageRes φ cB s j = b :=
  pullback.lift_snd _ _ _

private lemma stageMap_incl {i j : J} (g : i ⟶ j) :
    (fiberDiagram φ cB s).map g ≫ stageIncl φ cB s j = stageIncl φ cB s i ≫ A.map g :=
  pullback.lift_fst _ _ _

private lemma stageMap_res {i j : J} (g : i ⟶ j) :
    (fiberDiagram φ cB s).map g ≫ stageRes φ cB s j =
      stageRes φ cB s i ≫ (residueSpecDiagram B cB s).map g :=
  pullback.lift_snd _ _ _

/-- The morphism from the spectrum of the residue field at `s` to the apex of the cone. -/
private abbrev resApexHom : (residueSpecCone B cB s).pt ⟶ cB.pt :=
  cB.pt.fromSpecResidueField s

private lemma resApexHom_comp (j : J) :
    resApexHom cB s ≫ cB.π.app j =
      (residueSpecCone B cB s).π.app j ≫ stageFromSpec cB s j :=
  ((cB.π.app j).SpecMap_residueFieldMap_fromSpecResidueField s).symm

variable (cA : Cone A) (p : cA.pt ⟶ cB.pt)

/-- The fibre of the morphism `p` into the apex of the cone. -/
private abbrev limFiberObj : Scheme.{u} := pullback p (resApexHom cB s)

/-- The inclusion of the fibre of `p`. -/
private abbrev limIncl : limFiberObj cB s cA p ⟶ cA.pt := pullback.fst _ _

/-- The structure morphism of the fibre of `p` over the residue field at `s`. -/
private abbrev limRes : limFiberObj cB s cA p ⟶ (residueSpecCone B cB s).pt := pullback.snd _ _

private lemma lim_condition : limIncl cB s cA p ≫ p = limRes cB s cA p ≫ resApexHom cB s :=
  pullback.condition

private lemma lim_hom_ext {V : Scheme.{u}} {k l : V ⟶ limFiberObj cB s cA p}
    (h₁ : k ≫ limIncl cB s cA p = l ≫ limIncl cB s cA p)
    (h₂ : k ≫ limRes cB s cA p = l ≫ limRes cB s cA p) : k = l :=
  pullback.hom_ext h₁ h₂

/-- The morphism into the fibre of `p` given by its universal property. -/
private def limLift {V : Scheme.{u}} (a : V ⟶ cA.pt) (b : V ⟶ (residueSpecCone B cB s).pt)
    (w : a ≫ p = b ≫ resApexHom cB s) : V ⟶ limFiberObj cB s cA p :=
  pullback.lift a b w

private lemma limLift_incl {V : Scheme.{u}} (a : V ⟶ cA.pt)
    (b : V ⟶ (residueSpecCone B cB s).pt) (w : a ≫ p = b ≫ resApexHom cB s) :
    limLift cB s cA p a b w ≫ limIncl cB s cA p = a :=
  pullback.lift_fst _ _ _

private lemma limLift_res {V : Scheme.{u}} (a : V ⟶ cA.pt)
    (b : V ⟶ (residueSpecCone B cB s).pt) (w : a ≫ p = b ≫ resApexHom cB s) :
    limLift cB s cA p a b w ≫ limRes cB s cA p = b :=
  pullback.lift_snd _ _ _

section ConeData

variable (hp : ∀ j, cA.π.app j ≫ φ.app j = p ≫ cB.π.app j)

include hp

/-- The morphism from the fibre of the limit to the fibre of `φⱼ`. -/
private def fiberConeMap (j : J) :
    limFiberObj cB s cA p ⟶ (fiberDiagram φ cB s).obj j :=
  stageLift φ cB s (limIncl cB s cA p ≫ cA.π.app j)
    (limRes cB s cA p ≫ (residueSpecCone B cB s).π.app j) (by
      rw [Category.assoc, hp j, ← Category.assoc, lim_condition, Category.assoc,
        resApexHom_comp, ← Category.assoc])

private lemma fiberConeMap_incl (j : J) :
    fiberConeMap φ cB s cA p hp j ≫ stageIncl φ cB s j = limIncl cB s cA p ≫ cA.π.app j :=
  stageLift_incl _ _ _ _ _ _

private lemma fiberConeMap_res (j : J) :
    fiberConeMap φ cB s cA p hp j ≫ stageRes φ cB s j =
      limRes cB s cA p ≫ (residueSpecCone B cB s).π.app j :=
  stageLift_res _ _ _ _ _ _

private lemma fiberConeMap_naturality {i j : J} (g : i ⟶ j) :
    fiberConeMap φ cB s cA p hp i ≫ (fiberDiagram φ cB s).map g =
      fiberConeMap φ cB s cA p hp j := by
  refine stage_hom_ext φ cB s ?_ ?_
  · rw [Category.assoc, stageMap_incl, ← Category.assoc, fiberConeMap_incl, fiberConeMap_incl,
      Category.assoc, cA.w g]
  · rw [Category.assoc, stageMap_res, ← Category.assoc, fiberConeMap_res, fiberConeMap_res,
      Category.assoc, (residueSpecCone B cB s).w g]

/-- The cone of the fibres of the `φⱼ`, with apex the fibre of the limit. -/
private def fiberCone : Cone (fiberDiagram φ cB s) where
  pt := limFiberObj cB s cA p
  π :=
    { app := fiberConeMap φ cB s cA p hp
      naturality := fun _ _ g ↦
        (Category.id_comp _).trans (fiberConeMap_naturality φ cB s cA p hp g).symm }

omit hp

/-- The cone on the diagram of sources given by a cone on the diagram of fibres. -/
private def fiberConeLeft (t : Cone (fiberDiagram φ cB s)) : Cone A where
  pt := t.pt
  π :=
    { app := fun j ↦ t.π.app j ≫ stageIncl φ cB s j
      naturality := fun i j g ↦ by
        have h : t.π.app i ≫ (fiberDiagram φ cB s).map g = t.π.app j := t.w g
        refine (Category.id_comp _).trans ?_
        rw [← h, Category.assoc, stageMap_incl, Category.assoc] }

private lemma fiberConeLeft_π (t : Cone (fiberDiagram φ cB s)) (j : J) :
    (fiberConeLeft φ cB s t).π.app j = t.π.app j ≫ stageIncl φ cB s j := rfl

/-- The cone on the diagram of the spectra of the residue fields given by a cone on the diagram of
fibres. -/
private def fiberConeRes (t : Cone (fiberDiagram φ cB s)) :
    Cone (residueSpecDiagram B cB s) where
  pt := t.pt
  π :=
    { app := fun j ↦ t.π.app j ≫ stageRes φ cB s j
      naturality := fun i j g ↦ by
        have h : t.π.app i ≫ (fiberDiagram φ cB s).map g = t.π.app j := t.w g
        refine (Category.id_comp _).trans ?_
        rw [← h, Category.assoc, stageMap_res, Category.assoc] }

private lemma fiberConeRes_π (t : Cone (fiberDiagram φ cB s)) (j : J) :
    (fiberConeRes φ cB s t).π.app j = t.π.app j ≫ stageRes φ cB s j := rfl

include hp in
private lemma fiberConeSquare (hA : IsLimit cA) (hB : IsLimit cB)
    (hR : IsLimit (residueSpecCone B cB s)) (t : Cone (fiberDiagram φ cB s)) :
    hA.lift (fiberConeLeft φ cB s t) ≫ p =
      hR.lift (fiberConeRes φ cB s t) ≫ resApexHom cB s := by
  refine hB.hom_ext fun j ↦ ?_
  have hl : (hA.lift (fiberConeLeft φ cB s t) ≫ p) ≫ cB.π.app j =
      t.π.app j ≫ stageRes φ cB s j ≫ stageFromSpec cB s j :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun z ↦ hA.lift (fiberConeLeft φ cB s t) ≫ z) (hp j).symm).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (fun z ↦ z ≫ φ.app j)
              ((hA.fac (fiberConeLeft φ cB s t) j).trans (fiberConeLeft_π φ cB s t j))).trans
            ((Category.assoc _ _ _).trans
              (congrArg (fun z ↦ t.π.app j ≫ z) (stage_condition φ cB s j))))))
  have hr : (hR.lift (fiberConeRes φ cB s t) ≫ resApexHom cB s) ≫ cB.π.app j =
      t.π.app j ≫ stageRes φ cB s j ≫ stageFromSpec cB s j :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun z ↦ hR.lift (fiberConeRes φ cB s t) ≫ z) (resApexHom_comp cB s j)).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (fun z ↦ z ≫ stageFromSpec cB s j)
              ((hR.fac (fiberConeRes φ cB s t) j).trans (fiberConeRes_π φ cB s t j))).trans
            (Category.assoc _ _ _))))
  exact hl.trans hr.symm

/-- The morphism from the apex of a cone on the diagram of fibres to the fibre of the limit. -/
private def fiberConeLift (hA : IsLimit cA) (hB : IsLimit cB)
    (hR : IsLimit (residueSpecCone B cB s)) (t : Cone (fiberDiagram φ cB s)) :
    t.pt ⟶ limFiberObj cB s cA p :=
  limLift cB s cA p (hA.lift (fiberConeLeft φ cB s t)) (hR.lift (fiberConeRes φ cB s t))
    (fiberConeSquare φ cB s cA p hp hA hB hR t)

include hp in
private lemma fiberConeLift_comp (hA : IsLimit cA) (hB : IsLimit cB)
    (hR : IsLimit (residueSpecCone B cB s)) (t : Cone (fiberDiagram φ cB s)) (j : J) :
    fiberConeLift φ cB s cA p hp hA hB hR t ≫ fiberConeMap φ cB s cA p hp j = t.π.app j := by
  refine stage_hom_ext φ cB s ?_ ?_
  · exact (Category.assoc _ _ _).trans
      ((congrArg (fun z ↦ fiberConeLift φ cB s cA p hp hA hB hR t ≫ z)
          (fiberConeMap_incl φ cB s cA p hp j)).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (fun z ↦ z ≫ cA.π.app j)
              (limLift_incl cB s cA p _ _ (fiberConeSquare φ cB s cA p hp hA hB hR t))).trans
            ((hA.fac (fiberConeLeft φ cB s t) j).trans (fiberConeLeft_π φ cB s t j)))))
  · exact (Category.assoc _ _ _).trans
      ((congrArg (fun z ↦ fiberConeLift φ cB s cA p hp hA hB hR t ≫ z)
          (fiberConeMap_res φ cB s cA p hp j)).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (fun z ↦ z ≫ (residueSpecCone B cB s).π.app j)
              (limLift_res cB s cA p _ _ (fiberConeSquare φ cB s cA p hp hA hB hR t))).trans
            ((hR.fac (fiberConeRes φ cB s t) j).trans (fiberConeRes_π φ cB s t j)))))

include hp in
private lemma eq_fiberConeLift (hA : IsLimit cA) (hB : IsLimit cB)
    (hR : IsLimit (residueSpecCone B cB s)) (t : Cone (fiberDiagram φ cB s))
    (m : t.pt ⟶ limFiberObj cB s cA p)
    (hm : ∀ j, m ≫ fiberConeMap φ cB s cA p hp j = t.π.app j) :
    m = fiberConeLift φ cB s cA p hp hA hB hR t := by
  refine lim_hom_ext cB s cA p ?_ ?_
  · refine Eq.trans (hA.uniq (fiberConeLeft φ cB s t) (m ≫ limIncl cB s cA p) fun j ↦ ?_)
      (limLift_incl cB s cA p _ _ (fiberConeSquare φ cB s cA p hp hA hB hR t)).symm
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun z ↦ m ≫ z) (fiberConeMap_incl φ cB s cA p hp j).symm).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (fun z ↦ z ≫ stageIncl φ cB s j) (hm j)).trans
            (fiberConeLeft_π φ cB s t j).symm)))
  · refine Eq.trans (hR.uniq (fiberConeRes φ cB s t) (m ≫ limRes cB s cA p) fun j ↦ ?_)
      (limLift_res cB s cA p _ _ (fiberConeSquare φ cB s cA p hp hA hB hR t)).symm
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun z ↦ m ≫ z) (fiberConeMap_res φ cB s cA p hp j).symm).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (fun z ↦ z ≫ stageRes φ cB s j) (hm j)).trans
            (fiberConeRes_π φ cB s t j).symm)))

/-- **The fibre of a limit is the limit of the fibres**, at the images of the point `s`. -/
private def fiberConeIsLimit (hA : IsLimit cA) (hB : IsLimit cB)
    (hR : IsLimit (residueSpecCone B cB s)) : IsLimit (fiberCone φ cB s cA p hp) where
  lift := fiberConeLift φ cB s cA p hp hA hB hR
  fac := fiberConeLift_comp φ cB s cA p hp hA hB hR
  uniq := eq_fiberConeLift φ cB s cA p hp hA hB hR

end ConeData

private lemma isAffineHom_fiberDiagram_map {i j : J} (g : i ⟶ j) [IsAffineHom (A.map g)]
    [IsAffineHom (B.map g)] : IsAffineHom ((fiberDiagram φ cB s).map g) :=
  isAffineHom_pullback_map _ _ _ _ (A.map g) (Spec.map (residueTransition B cB s g)) (B.map g)
    (φ.naturality g).symm (specMap_residueTransition B cB s g).symm

private lemma compactSpace_fiberDiagram_obj (j : J) [QuasiCompact (φ.app j)] :
    CompactSpace ((fiberDiagram φ cB s).obj j) :=
  (quasiCompact_iff_compactSpace
    (pullback.snd (φ.app j) ((B.obj j).fromSpecResidueField (cB.π.app j s)))).mp inferInstance

private lemma quasiSeparatedSpace_fiberDiagram_obj (j : J) [QuasiSeparated (φ.app j)] :
    QuasiSeparatedSpace ((fiberDiagram φ cB s).obj j) :=
  have : QuasiSeparated
      (pullback.snd (φ.app j) ((B.obj j).fromSpecResidueField (cB.π.app j s))) :=
    MorphismProperty.of_isPullback (P := @QuasiSeparated) (IsPullback.of_hasPullback _ _)
      inferInstance
  quasiSeparatedSpace_of_quasiSeparated
    (pullback.snd (φ.app j) ((B.obj j).fromSpecResidueField (cB.π.app j s)))

end Fiber

/-! ### Idempotents of a filtered colimit -/

/-- **An idempotent of a filtered colimit of rings comes from an idempotent of one of the
rings.** -/
private lemma exists_idempotent_of_isColimit {K : Type u} [Category.{u} K] [IsFiltered K]
    (G : K ⥤ CommRingCat.{u}) {d : Cocone G} (hd : IsColimit d) (e : d.pt)
    (he : IsIdempotentElem e) :
    ∃ (k : K) (a : G.obj k), IsIdempotentElem a ∧ d.ι.app k a = e := by
  obtain ⟨i, a, ha⟩ := Concrete.isColimit_exists_rep G hd e
  have ha' : d.ι.app i (a * a) = d.ι.app i a := by
    rw [map_mul, ha]
    exact he
  obtain ⟨j, g, hg⟩ :=
    (Types.FilteredColimit.isColimit_eq_iff' (isColimitOfPreserves (forget _) hd)
      (a * a) a).mp ha'
  refine ⟨j, G.map g a, ?_, (ConcreteCategory.congr_hom (d.w g) a).trans ha⟩
  change G.map g a * G.map g a = G.map g a
  rw [← map_mul]
  exact hg

/-- **An idempotent global function on a cofiltered limit of schemes with affine transition
morphisms comes from an idempotent on one of the schemes.** -/
private lemma exists_idempotent_appTop_of_isLimit {K : Type u} [Category.{u} K] [IsCofiltered K]
    (E : K ⥤ Scheme.{u}) (d : Cone E) (hd : IsLimit d)
    [∀ {i j : K} (g : i ⟶ j), IsAffineHom (E.map g)]
    [∀ k, CompactSpace (E.obj k)] [∀ k, QuasiSeparatedSpace (E.obj k)]
    (e : Γ(d.pt, ⊤)) (he : IsIdempotentElem e) :
    ∃ (k : K) (a : Γ(E.obj k, ⊤)), IsIdempotentElem a ∧ (d.π.app k).appTop a = e := by
  obtain ⟨h⟩ := nonempty_isColimit_Γ_mapCocone E d hd
  obtain ⟨k, a, ha, heq⟩ := exists_idempotent_of_isColimit _ h e he
  exact ⟨k.unop, a, ha, heq⟩

/-! ### The extension property along a commutative square -/

/-- For morphisms with `k ≫ ι' = ι ≫ a`, the pullback along `k` of the restriction to `G` of a
section over `U ⊆ Y` is the restriction to `F` of its pullback along `a`. -/
private lemma appTop_appLE_comm_of_fiber {X Y F G : Scheme.{u}} (ι : F ⟶ X) (ι' : G ⟶ Y)
    (a : X ⟶ Y) (k : F ⟶ G) (hk : k ≫ ι' = ι ≫ a) (U : Y.Opens) (W : X.Opens) (hV : W ≤ a ⁻¹ᵁ U)
    (hW : ι ⁻¹ᵁ W = ⊤) (hU : ι' ⁻¹ᵁ U = ⊤) (v : Γ(Y, U)) :
    k.appTop (ι'.appLE U ⊤ hU.ge v) = ι.appLE W ⊤ hW.ge (a.appLE U W hV v) := by
  have H₁ := Scheme.Hom.appLE_comp_appLE ι a U W ⊤ hV hW.ge
  have H₂ := Scheme.Hom.appLE_comp_appLE k ι' U ⊤ ⊤ hU.ge le_top
  have Htop : k.appLE ⊤ ⊤ le_top = k.appTop := k.appLE_eq_app
  rw [Htop, DCAG.AffineAlgebraEquivalence.appLE_congr_hom hk] at H₂
  · exact (ConcreteCategory.congr_hom H₂ v).trans (ConcreteCategory.congr_hom H₁ v).symm
  · refine hW.ge.trans ?_
    rw [Scheme.Hom.comp_preimage]
    exact ι.preimage_mono hV

/-- **The extension property passes along a commutative square** with sides `f : X ⟶ S`,
`g : Y ⟶ T`, `a : X ⟶ Y` and `b : S ⟶ T`: if a function `e` on the fibre of `g` at `b(s)` extends
over a neighbourhood of `b(s)`, then its pullback to the fibre of `f` at `s` extends over a
neighbourhood of `s`. -/
theorem extendsOverNeighbourhood_of_commSq {X S Y T : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ T)
    (a : X ⟶ Y) (b : S ⟶ T) (h : a ≫ g = f ≫ b) (s : S)
    (k : f.fiber s ⟶ g.fiber (b s)) (hk : k ≫ g.fiberι (b s) = f.fiberι s ≫ a)
    (e : Γ(g.fiber (b s), ⊤)) (hext : ExtendsOverNeighbourhood g (b s) e) :
    ExtendsOverNeighbourhood f s (k.appTop e) := by
  obtain ⟨U, hsU, v, hv⟩ := hext
  have hV : f ⁻¹ᵁ (b ⁻¹ᵁ U) ≤ a ⁻¹ᵁ (g ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage a g, h, Scheme.Hom.comp_preimage]
  have hbs : s ∈ b ⁻¹ᵁ U := hsU
  refine ⟨b ⁻¹ᵁ U, hbs, a.appLE (g ⁻¹ᵁ U) (f ⁻¹ᵁ (b ⁻¹ᵁ U)) hV v, ?_⟩
  rw [← hv]
  exact (appTop_appLE_comm_of_fiber (f.fiberι s) (g.fiberι (b s)) a k hk _ _ hV
    (fiberι_preimage_preimage_eq_top f hbs) (fiberι_preimage_preimage_eq_top g hsU) v).symm

/-! ### The extension property is local on the base -/

/-- For a cartesian square with sides `g : Y ⟶ T`, `f : X ⟶ S` and open immersions `a : Y ⟶ X`,
`b : T ⟶ S`, every section of `𝒪_Y` over `g⁻¹(V)` is the pullback of a section of `𝒪_X` over
`f⁻¹(b(V))`. -/
private lemma exists_appLE_eq_of_isPullback {X S Y T : Scheme.{u}} {f : X ⟶ S} {g : Y ⟶ T}
    {a : Y ⟶ X} {b : T ⟶ S} [IsOpenImmersion a] [IsOpenImmersion b] (H : IsPullback g a b f)
    (V : T.Opens) (hle : g ⁻¹ᵁ V ≤ a ⁻¹ᵁ (f ⁻¹ᵁ (b ''ᵁ V))) (z : Γ(Y, g ⁻¹ᵁ V)) :
    ∃ w : Γ(X, f ⁻¹ᵁ (b ''ᵁ V)), a.appLE (f ⁻¹ᵁ (b ''ᵁ V)) (g ⁻¹ᵁ V) hle w = z := by
  have hOpen : a ''ᵁ (g ⁻¹ᵁ V) = f ⁻¹ᵁ (b ''ᵁ V) :=
    IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback H V
  have hs := (ConcreteCategory.bijective_of_isIso (a.appIso (g ⁻¹ᵁ V)).hom).2
  rw [Scheme.Hom.appIso_hom'] at hs
  generalize f ⁻¹ᵁ (b ''ᵁ V) = W at hOpen hle ⊢
  subst hOpen
  exact hs z

/-- **The extension property is local on the base.**  For a cartesian square with sides `g : Y ⟶ T`,
`f : X ⟶ S` and open immersions `a : Y ⟶ X`, `b : T ⟶ S`: if every idempotent on the fibre of `g` at
`t` extends over a neighbourhood of `t`, then every idempotent on the fibre of `f` at `b(t)` extends
over a neighbourhood of `b(t)`. -/
theorem extendsOverNeighbourhood_of_isPullback {X S Y T : Scheme.{u}} {f : X ⟶ S}
    {g : Y ⟶ T} {a : Y ⟶ X} {b : T ⟶ S} [IsOpenImmersion a] [IsOpenImmersion b]
    (H : IsPullback g a b f) (t : T) (e : Γ(f.fiber (b t), ⊤)) (he : IsIdempotentElem e)
    (hg : ∀ e' : Γ(g.fiber t, ⊤), IsIdempotentElem e' → ExtendsOverNeighbourhood g t e') :
    ExtendsOverNeighbourhood f (b t) e := by
  let k : g.fiber t ⟶ f.fiber (b t) :=
    pullback.map g (T.fromSpecResidueField t) f (S.fromSpecResidueField (b t)) a
      (Spec.map (b.residueFieldMap t)) b H.w
      (b.SpecMap_residueFieldMap_fromSpecResidueField t).symm
  have hk : k ≫ f.fiberι (b t) = g.fiberι t ≫ a := pullback.lift_fst _ _ _
  have : IsIso k :=
    (isPullback_fiberToSpecResidueField_of_isPullback H.flip t).isIso_fst_of_isIso
  obtain ⟨V, ht, z, hz⟩ := hg (k.appTop e) (he.map _)
  have hsU : b t ∈ b ''ᵁ V := ⟨t, ht, rfl⟩
  have hle : g ⁻¹ᵁ V ≤ a ⁻¹ᵁ (f ⁻¹ᵁ (b ''ᵁ V)) := by
    intro x hx
    change f (a x) ∈ b ''ᵁ V
    rw [← Scheme.Hom.comp_apply, ← H.w, Scheme.Hom.comp_apply]
    exact ⟨g x, hx, rfl⟩
  obtain ⟨w, hw⟩ := exists_appLE_eq_of_isPullback H V hle z
  refine ⟨b ''ᵁ V, hsU, w, ?_⟩
  have : IsIso k.appTop := inferInstanceAs (IsIso (Scheme.Γ.map k.op))
  apply (ConcreteCategory.bijective_of_isIso k.appTop).1
  rw [← hz, ← hw]
  exact appTop_appLE_comm_of_fiber (g.fiberι t) (f.fiberι (b t)) a k hk _ _ hle
    (fiberι_preimage_preimage_eq_top g ht) (fiberι_preimage_preimage_eq_top f hsU) w

/-! ### Proper morphisms -/

/-- The morphism from the diagram of sources to the diagram of targets of a diagram of arrows. -/
private def leftToRight {J : Type u} [Category.{u} J] (D : J ⥤ Arrow Scheme.{u}) :
    (D ⋙ Arrow.leftFunc) ⟶ (D ⋙ Arrow.rightFunc) where
  app j := (D.obj j).hom
  naturality _ _ g := (D.map g).w

/-- A scheme of finite type over the terminal scheme is locally Noetherian. -/
private lemma isLocallyNoetherian_of_locallyOfFiniteType_terminal (T : Scheme.{u})
    [LocallyOfFiniteType (terminal.from T)] : IsLocallyNoetherian T := by
  have : IsNoetherianRing (ULift.{u} ℤ) := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  have : IsLocallyNoetherian (⊤_ Scheme.{u}) :=
    LocallyOfFiniteType.isLocallyNoetherian
      (terminalIsTerminal.uniqueUpToIso specULiftZIsTerminal).hom
  exact LocallyOfFiniteType.isLocallyNoetherian (terminal.from T)

/-- The extension property for the idempotents on the fibres of a cofiltered limit of proper
morphisms of locally Noetherian schemes with affine transition morphisms. -/
private theorem extendsOverNeighbourhood_of_isLimit {J : Type u} [Category.{u} J] [IsCofiltered J]
    (D : J ⥤ Arrow Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    (haff : ∀ {i j : J} (g : i ⟶ j), IsAffineHom (D.map g).left ∧ IsAffineHom (D.map g).right)
    (hD : ∀ j, IsProper (D.obj j).hom) (hN : ∀ j, IsLocallyNoetherian (D.obj j).right)
    (s : c.pt.right) (e : Γ(c.pt.hom.fiber s, ⊤)) (he : IsIdempotentElem e) :
    ExtendsOverNeighbourhood c.pt.hom s e := by
  let φ := leftToRight D
  let cA := Arrow.leftFunc.mapCone c
  let cB := Arrow.rightFunc.mapCone c
  have haffl : ∀ {i j : J} (g : i ⟶ j), IsAffineHom ((D ⋙ Arrow.leftFunc).map g) :=
    fun g ↦ (haff g).1
  have haffr : ∀ {i j : J} (g : i ⟶ j), IsAffineHom ((D ⋙ Arrow.rightFunc).map g) :=
    fun g ↦ (haff g).2
  have hφ : ∀ j, IsProper (φ.app j) := hD
  have hp : ∀ j, cA.π.app j ≫ φ.app j = c.pt.hom ≫ cB.π.app j := fun j ↦ (c.π.app j).w
  have hB := isLimitRightFuncMapCone D c hc
  have hFib := fiberConeIsLimit φ cB s cA c.pt.hom hp (isLimitLeftFuncMapCone D c hc) hB
    (residueSpecConeIsLimit (D ⋙ Arrow.rightFunc) cB s hB)
  have : ∀ {i j : J} (g : i ⟶ j), IsAffineHom ((fiberDiagram φ cB s).map g) :=
    fun g ↦ isAffineHom_fiberDiagram_map φ cB s g
  have : ∀ j, CompactSpace ((fiberDiagram φ cB s).obj j) :=
    fun j ↦ compactSpace_fiberDiagram_obj φ cB s j
  have : ∀ j, QuasiSeparatedSpace ((fiberDiagram φ cB s).obj j) :=
    fun j ↦ quasiSeparatedSpace_fiberDiagram_obj φ cB s j
  obtain ⟨j, a, ha, rfl⟩ := exists_idempotent_appTop_of_isLimit (fiberDiagram φ cB s)
    (fiberCone φ cB s cA c.pt.hom hp) hFib e he
  exact extendsOverNeighbourhood_of_commSq c.pt.hom (D.obj j).hom (c.π.app j).left
    (c.π.app j).right (c.π.app j).w s _ (fiberConeMap_incl φ cB s cA c.pt.hom hp j) a
    (DCAG.FormalFunctions.extendsOverNeighbourhood_of_isLocallyNoetherian (D.obj j).hom
      ((c.π.app j).right s) a ha)

/-- The extension property for the idempotents on the fibres of a proper morphism to a quasi-compact
and quasi-separated scheme. -/
private theorem extendsOverNeighbourhood_of_isProper_of_qcqs {X S : Scheme.{u}} (f : X ⟶ S)
    [IsProper f] [CompactSpace S] [QuasiSeparatedSpace S] (s : S) (e : Γ(f.fiber s, ⊤))
    (he : IsIdempotentElem e) : ExtendsOverNeighbourhood f s e := by
  obtain ⟨I, hI, hne, hdir, D, c, hproper, hftype, haff, ⟨hc⟩, ⟨iso⟩⟩ :=
    AlgebraicGeometry.exists_isLimit_isProper_finiteType_arrow f
  let := hI
  let := hne
  let := hdir
  have : IsCofilteredOrEmpty Iᵒᵖ := AlgebraicGeometry.isCofilteredOrEmpty_opposite_of_isDirected
  have : Nonempty Iᵒᵖ := Nonempty.map op hne
  have : IsCofiltered Iᵒᵖ := ⟨⟩
  refine extendsOverNeighbourhood_of_isLimit D (c.extend iso.inv) (hc.extendIso iso.inv) haff
    hproper (fun j ↦ ?_) s e he
  have := (hftype j).1
  exact isLocallyNoetherian_of_locallyOfFiniteType_terminal (D.obj j).right

/-- **Idempotents extend from the fibres of a proper morphism** ([Stacks, Tag 0G7X]): for a proper
morphism `f : X ⟶ S` and a point `s` of `S`, every idempotent of `Γ(X_s, 𝒪)` is the restriction of a
section of `𝒪_X` over `f⁻¹(U)`, for some open neighbourhood `U` of `s`. -/
@[stacks 0G7X]
theorem extendsOverNeighbourhood_of_isProper {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    (s : S) (e : Γ(f.fiber s, ⊤)) (he : IsIdempotentElem e) :
    ExtendsOverNeighbourhood f s e := by
  obtain ⟨U, hU, hs, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top s)
  have : IsAffine (U : Scheme.{u}) := hU
  have H : IsPullback (f ∣_ U) (f ⁻¹ᵁ U).ι U.ι f := isPullback_morphismRestrict f U
  have : IsProper (f ∣_ U) :=
    MorphismProperty.of_isPullback (P := @IsProper) H.flip inferInstance
  exact extendsOverNeighbourhood_of_isPullback H ⟨s, hs⟩ e he fun e' he' ↦
    extendsOverNeighbourhood_of_isProper_of_qcqs (f ∣_ U) ⟨s, hs⟩ e' he'

end DCAG.AlgebraicGeometry.Fibres

end
