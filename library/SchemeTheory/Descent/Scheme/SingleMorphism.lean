/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Scheme/SingleMorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.Germs.EffectiveDescentData

/-!
# Descent data relative to one morphism of schemes

## Main definitions

* `AlgebraicGeometry.DescentDatum`: the category of descent data relative to `f : X ⟶ S`, that is,
  of schemes `V` over `X` with an isomorphism `φ : V ×[S] X ≃ X ×[S] V` over `X ×[S] X` that
  satisfies the cocycle condition.
* `AlgebraicGeometry.DescentDatum.over`, `AlgebraicGeometry.DescentDatum.transition`: the scheme `V`
  and the isomorphism `φ`.
* `AlgebraicGeometry.DescentDatum.canonical`: the canonical descent datum of a scheme over `S`.

## Main results

* `AlgebraicGeometry.DescentDatum.diagHom_eq_id`: the pullback of `φ` along the diagonal of `X` is
  the identity.

## References

* [Stacks Project, Tag 023V](https://stacks.math.columbia.edu/tag/023V)
* [Stacks Project, Tag 023W](https://stacks.math.columbia.edu/tag/023W)
* [Stacks Project, Tag 02VP](https://stacks.math.columbia.edu/tag/02VP)
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry

open CategoryTheory Limits

variable {X S : Scheme.{u}}

/-- The category of descent data relative to `f : X ⟶ S`: schemes `V` over `X` with an isomorphism
`V ×[S] X ≃ X ×[S] V` over `X ×[S] X` that satisfies the cocycle condition. -/
@[stacks 023V "(1) descent datum for V/X/S, (2) descent datum relative to X ⟶ S",
  sga "3 IV 2.1" "descent datum"]
abbrev DescentDatum (f : X ⟶ S) :=
  DescentData (S := S) (X := fun _ : Unit ↦ X) (fun _ ↦ f)

namespace DescentDatum

variable {f : X ⟶ S}

/-- The scheme `V` over `X` of a descent datum. -/
abbrev over (D : DescentDatum f) : Over X := D.obj ()

/-- The gluing isomorphism `φ` of a descent datum, as an isomorphism over `X ×[S] X`. -/
abbrev transition (D : DescentDatum f) :
    Over.mk (prod.map (structureMap f D.over) (𝟙 (Over.mk f))) ≅
      Over.mk (prod.map (𝟙 (Over.mk f)) (structureMap f D.over)) :=
  D.gluing () ()

/-- The gluing isomorphism `V ×[S] X ≃ X ×[S] V` on the fibre products of schemes. -/
abbrev transitionPullbackIso (D : DescentDatum f) :
    pullback (D.over.hom ≫ f) f ≅ pullback f (D.over.hom ≫ f) :=
  D.gluingPullbackIso () ()

/-- The cocycle condition on `X ×[S] X ×[S] X`. -/
lemma cocycle_triangle (D : DescentDatum f) :
    prod.map D.transition.hom.left (𝟙 (Over.mk f)) ≫ prodMapLastTwo D.transition.hom.left =
      prodMapFirstThird D.transition.hom.left :=
  D.cocycle () () ()

/-- The descent datum given by a scheme `V` over `X` and an isomorphism `φ` with the cocycle
condition. -/
abbrev mk' (V : Over X)
    (φ : Over.mk (prod.map (structureMap f V) (𝟙 (Over.mk f))) ≅
      Over.mk (prod.map (𝟙 (Over.mk f)) (structureMap f V)))
    (cocycle : prod.map φ.hom.left (𝟙 (Over.mk f)) ≫ prodMapLastTwo φ.hom.left =
      prodMapFirstThird φ.hom.left) : DescentDatum f where
  obj _ := V
  gluing _ _ := φ
  cocycle _ _ _ := cocycle

/-- The scheme of `mk' V φ` is `V`. -/
@[simp]
lemma mk'_over (V : Over X)
    (φ : Over.mk (prod.map (structureMap f V) (𝟙 (Over.mk f))) ≅
      Over.mk (prod.map (𝟙 (Over.mk f)) (structureMap f V)))
    (cocycle : prod.map φ.hom.left (𝟙 (Over.mk f)) ≫ prodMapLastTwo φ.hom.left =
      prodMapFirstThird φ.hom.left) : (mk' V φ cocycle).over = V := rfl

/-- The gluing isomorphism of `mk' V φ` is `φ`. -/
@[simp]
lemma mk'_transition (V : Over X)
    (φ : Over.mk (prod.map (structureMap f V) (𝟙 (Over.mk f))) ≅
      Over.mk (prod.map (𝟙 (Over.mk f)) (structureMap f V)))
    (cocycle : prod.map φ.hom.left (𝟙 (Over.mk f)) ≫ prodMapLastTwo φ.hom.left =
      prodMapFirstThird φ.hom.left) : (mk' V φ cocycle).transition = φ := rfl

/-- The scheme over `X` of a descent datum, as a functor. -/
abbrev forget (f : X ⟶ S) : DescentDatum f ⥤ Over X :=
  DescentData.evaluation (f := fun _ ↦ f) ()

/-- The canonical descent datum of a scheme over `S`, as a functor. -/
abbrev canonical (f : X ⟶ S) : Over S ⥤ DescentDatum f :=
  DescentData.canonicalFunctor f

/-- There are descent data relative to `f`. -/
instance (f : X ⟶ S) : Nonempty (DescentDatum f) :=
  ⟨(canonical f).obj (Over.mk (𝟙 S))⟩

/-! ### The pullback of the gluing isomorphism along the diagonal -/

/-- The morphism `v ↦ (v, f v)` from `V` to `V ×[S] X`, with `f v` the image of `v` in `X`. -/
abbrev diagLeft (f : X ⟶ S) (V : Over X) :
    (Over.map f).obj V ⟶ (Over.map f).obj V ⨯ Over.mk f :=
  prod.lift (𝟙 _) (structureMap f V)

/-- The morphism `v ↦ (f v, v)` from `V` to `X ×[S] V`, with `f v` the image of `v` in `X`. -/
abbrev diagRight (f : X ⟶ S) (V : Over X) :
    (Over.map f).obj V ⟶ Over.mk f ⨯ (Over.map f).obj V :=
  prod.lift (structureMap f V) (𝟙 _)

/-- The endomorphism of `V` given by the pullback of `φ` along the diagonal of `X`. -/
abbrev diagHom (D : DescentDatum f) :
    (Over.map f).obj D.over ⟶ (Over.map f).obj D.over :=
  diagLeft f D.over ≫ D.transition.hom.left ≫ prod.snd

/-- The restriction of `φ` to the diagonal in terms of its components. -/
lemma diagLeft_comp_transition (D : DescentDatum f) :
    diagLeft f D.over ≫ D.transition.hom.left =
      prod.lift (structureMap f D.over) D.diagHom := by
  apply prod.hom_ext <;> simp

/-- The endomorphism `diagHom` is idempotent. -/
lemma diagHom_idem (D : DescentDatum f) : D.diagHom ≫ D.diagHom = D.diagHom := by
  have key : prod.lift D.diagHom (structureMap f D.over) ≫ D.transition.hom.left ≫ prod.snd =
      D.diagHom := by
    have h := congrArg (fun g ↦ prod.lift (diagLeft f D.over) (structureMap f D.over) ≫ g ≫
      (prod.snd : _ ⟶ (Over.map f).obj D.over)) (D.cocycle () () ())
    simp only [prodMapLastTwo, prodMapFirstThird, prod.associator_hom, prod.associator_inv,
      prod.braiding_hom] at h
    simpa [prod.comp_lift, prod.comp_lift_assoc] using h
  calc D.diagHom ≫ D.diagHom
      = (D.diagHom ≫ diagLeft f D.over) ≫ D.transition.hom.left ≫ prod.snd := by
        simp only [Category.assoc]
    _ = prod.lift D.diagHom (structureMap f D.over) ≫ D.transition.hom.left ≫ prod.snd := by
        congr 1
        apply prod.hom_ext <;> simp
    _ = D.diagHom := key

/-- The endomorphism `diagHom` has a right inverse. -/
lemma diagHom_comp_inv (D : DescentDatum f) :
    D.diagHom ≫ diagRight f D.over ≫ D.transition.inv.left ≫ prod.fst =
      𝟙 ((Over.map f).obj D.over) := by
  have hdiag : D.diagHom ≫ diagRight f D.over =
      diagLeft f D.over ≫ D.transition.hom.left := by
    rw [diagLeft_comp_transition]
    apply prod.hom_ext <;> simp
  rw [← Category.assoc, hdiag]
  simp

/-- The endomorphism `diagHom` is the identity. -/
lemma diagHom_eq_id (D : DescentDatum f) :
    D.diagHom = 𝟙 ((Over.map f).obj D.over) :=
  calc D.diagHom
      = D.diagHom ≫ D.diagHom ≫ diagRight f D.over ≫ D.transition.inv.left ≫ prod.fst := by
        rw [D.diagHom_comp_inv, Category.comp_id]
    _ = (D.diagHom ≫ D.diagHom) ≫ diagRight f D.over ≫ D.transition.inv.left ≫ prod.fst := by
        simp only [Category.assoc]
    _ = D.diagHom ≫ diagRight f D.over ≫ D.transition.inv.left ≫ prod.fst := by
        rw [D.diagHom_idem]
    _ = 𝟙 ((Over.map f).obj D.over) := D.diagHom_comp_inv

end DescentDatum

end AlgebraicGeometry
