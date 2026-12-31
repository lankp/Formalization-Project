/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SpacesEtalePostcompProduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpacesEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpacesEtalePostcomp

/-!
# Base change along an étale morphism as a product

Let `τ : U ⟶ X` be an étale morphism of algebraic spaces and `V` étale over `X`. Then `V ×_X U` with
its two projections is the product of `U` and `V` in the category of algebraic spaces étale over
`X`. This is the identification `U ×_X V = U ⨯ V` in the proof of Stacks 03M8.

## Main definitions

* `AlgebraicGeometry.Space.isLimitBinaryFanPostcompBaseChange`: the base change is the product.
* `AlgebraicGeometry.Space.postcompBaseChangeOverMap`: the morphism `V ×_X R ⟶ V ×_X U` given by a
  morphism `R ⟶ U` over `X`.

## References

* [Stacks Project, Tag 03G0](https://stacks.math.columbia.edu/tag/03G0)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03LP](https://stacks.math.columbia.edu/tag/03LP)
* [Stacks Project, Tag 03M8](https://stacks.math.columbia.edu/tag/03M8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X U : AlgebraicSpaces B S hS}

/-- The source of an étale morphism `τ : U ⟶ X`, as an algebraic space étale over `X`. -/
abbrev etaleOverObj (τ : U ⟶ X) (hτ : IsEtale B S hS τ.hom) : SpacesEtale B S hS X :=
  ⟨Over.mk τ, hτ⟩

variable (τ : U ⟶ X) (hτ : IsEtale B S hS τ.hom)

/-! ### The product from a cartesian square over `τ` -/

/-- A morphism `W ⟶ U` and a morphism `W ⟶ V` over `X` have the same composite to `X`. -/
theorem etaleOver_lift_w {V W : SpacesEtale B S hS X} (x : W ⟶ etaleOverObj B S hS τ hτ)
    (y : W ⟶ V) :
    y.hom.left ≫ V.1.hom = x.hom.left ≫ τ :=
  (Over.w y.hom).trans (Over.w x.hom).symm

variable {Z V : SpacesEtale B S hS X} (pU : Z ⟶ etaleOverObj B S hS τ hτ) (pV : Z ⟶ V)

/-- Let `Z = V ×_X U` be a cartesian square of algebraic spaces étale over `X`. The morphism `W ⟶ Z`
given by morphisms `W ⟶ U` and `W ⟶ V` over `X`. -/
noncomputable def isPullbackOverEtaleLift
    (h : IsPullback pV.hom.left pU.hom.left V.1.hom τ) {W : SpacesEtale B S hS X}
    (x : W ⟶ etaleOverObj B S hS τ hτ) (y : W ⟶ V) : W ⟶ Z :=
  ObjectProperty.homMk (Over.homMk
    (h.lift y.hom.left x.hom.left (etaleOver_lift_w B S hS τ hτ x y))
    (by rw [← Over.w pU.hom, ← Category.assoc, h.lift_snd]; exact Over.w x.hom))

/-- The composite of `isPullbackOverEtaleLift` with the projection to `U` is the given morphism. -/
@[simp]
theorem isPullbackOverEtaleLift_fst (h : IsPullback pV.hom.left pU.hom.left V.1.hom τ)
    {W : SpacesEtale B S hS X} (x : W ⟶ etaleOverObj B S hS τ hτ) (y : W ⟶ V) :
    isPullbackOverEtaleLift B S hS τ hτ pU pV h x y ≫ pU = x :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (h.lift_snd _ _ _))

/-- The composite of `isPullbackOverEtaleLift` with the projection to `V` is the given morphism. -/
@[simp]
theorem isPullbackOverEtaleLift_snd (h : IsPullback pV.hom.left pU.hom.left V.1.hom τ)
    {W : SpacesEtale B S hS X} (x : W ⟶ etaleOverObj B S hS τ hτ) (y : W ⟶ V) :
    isPullbackOverEtaleLift B S hS τ hτ pU pV h x y ≫ pV = y :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (h.lift_fst _ _ _))

/-- Morphisms over `X` into a fibre product `V ×_X U` are equal if their composites with the two
projections are. -/
theorem isPullbackOverEtale_hom_ext (h : IsPullback pV.hom.left pU.hom.left V.1.hom τ)
    {W : SpacesEtale B S hS X} {m m' : W ⟶ Z} (h₁ : m ≫ pU = m' ≫ pU)
    (h₂ : m ≫ pV = m' ≫ pV) :
    m = m' :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (h.hom_ext
    (congrArg (fun k ↦ k.hom.left) h₂) (congrArg (fun k ↦ k.hom.left) h₁)))

/-- A fibre product `Z = V ×_X U` of algebraic spaces étale over `X` is the product of `U` and `V`
in the category of algebraic spaces étale over `X`. -/
noncomputable def isLimitBinaryFanOfIsPullbackOverEtale
    (h : IsPullback pV.hom.left pU.hom.left V.1.hom τ) :
    IsLimit (BinaryFan.mk pU pV) :=
  BinaryFan.isLimitMk
    (fun s ↦ isPullbackOverEtaleLift B S hS τ hτ pU pV h s.fst s.snd)
    (fun s ↦ isPullbackOverEtaleLift_fst B S hS τ hτ pU pV h s.fst s.snd)
    (fun s ↦ isPullbackOverEtaleLift_snd B S hS τ hτ pU pV h s.fst s.snd)
    (fun s _m h₁ h₂ ↦ isPullbackOverEtale_hom_ext B S hS τ hτ pU pV h
      (h₁.trans (isPullbackOverEtaleLift_fst B S hS τ hτ pU pV h s.fst s.snd).symm)
      (h₂.trans (isPullbackOverEtaleLift_snd B S hS τ hτ pU pV h s.fst s.snd).symm))

/-! ### The postcomposed base change -/

section

variable (bc : SpacesBaseChange B S hS τ)

/-- The projection `V ×_X U ⟶ U` over `X`. -/
noncomputable def postcompBaseChangeFst (V : SpacesEtale B S hS X) :
    (spacesEtalePostcomp B S hS τ hτ).obj (bc.functor.obj V) ⟶ etaleOverObj B S hS τ hτ :=
  ObjectProperty.homMk (Over.homMk (bc.functor.obj V).1.hom rfl)

/-- The projection `V ×_X U ⟶ V` over `X`. -/
noncomputable def postcompBaseChangeSnd (V : SpacesEtale B S hS X) :
    (spacesEtalePostcomp B S hS τ hτ).obj (bc.functor.obj V) ⟶ V :=
  ObjectProperty.homMk (Over.homMk (bc.projection.app V) (bc.isPullback V).w)

/-- The two projections of `V ×_X U` form a cartesian square of algebraic spaces. -/
theorem isPullback_postcompBaseChange (V : SpacesEtale B S hS X) :
    IsPullback (postcompBaseChangeSnd B S hS τ hτ bc V).hom.left
      (postcompBaseChangeFst B S hS τ hτ bc V).hom.left V.1.hom τ :=
  bc.isPullback V

/-- Let `τ : U ⟶ X` be étale and `V` étale over `X`. The base change `V ×_X U`, as an algebraic
space over `X`, is the product of `U` and `V` in the category of algebraic spaces étale over `X`. -/
noncomputable def isLimitBinaryFanPostcompBaseChange (V : SpacesEtale B S hS X) :
    IsLimit (BinaryFan.mk (postcompBaseChangeFst B S hS τ hτ bc V)
      (postcompBaseChangeSnd B S hS τ hτ bc V)) :=
  isLimitBinaryFanOfIsPullbackOverEtale B S hS τ hτ _ _
    (isPullback_postcompBaseChange B S hS τ hτ bc V)

/-- The projection `V ×_X U ⟶ U` is natural in `V`. -/
@[simp]
theorem postcompBaseChange_map_fst {V V' : SpacesEtale B S hS X} (k : V ⟶ V') :
    (spacesEtalePostcomp B S hS τ hτ).map (bc.functor.map k) ≫
        postcompBaseChangeFst B S hS τ hτ bc V' =
      postcompBaseChangeFst B S hS τ hτ bc V :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Over.w (bc.functor.map k).hom))

/-- The projection `V ×_X U ⟶ V` is natural in `V`. -/
@[simp]
theorem postcompBaseChange_map_snd {V V' : SpacesEtale B S hS X} (k : V ⟶ V') :
    (spacesEtalePostcomp B S hS τ hτ).map (bc.functor.map k) ≫
        postcompBaseChangeSnd B S hS τ hτ bc V' =
      postcompBaseChangeSnd B S hS τ hτ bc V ≫ k :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (bc.projection.naturality k))

end

/-! ### Change of the étale morphism -/

section

variable {R : AlgebraicSpaces B S hS} {ρ : R ⟶ X} (hρ : IsEtale B S hS ρ.hom) (θ : R ⟶ U)
    (hθ : θ ≫ τ = ρ) (bcρ : SpacesBaseChange B S hS ρ) (bcτ : SpacesBaseChange B S hS τ)

/-- A morphism `θ : R ⟶ U` with `θ ≫ τ = ρ`, as a morphism of algebraic spaces étale over `X`. -/
abbrev etaleOverMap : etaleOverObj B S hS ρ hρ ⟶ etaleOverObj B S hS τ hτ :=
  ObjectProperty.homMk (Over.homMk θ hθ)

/-- The morphism `V ×_X R ⟶ V ×_X U` given by a morphism `θ : R ⟶ U` over `X`. -/
noncomputable def postcompBaseChangeOverMap (V : SpacesEtale B S hS X) :
    (spacesEtalePostcomp B S hS ρ hρ).obj (bcρ.functor.obj V) ⟶
      (spacesEtalePostcomp B S hS τ hτ).obj (bcτ.functor.obj V) :=
  isPullbackOverEtaleLift B S hS τ hτ (postcompBaseChangeFst B S hS τ hτ bcτ V)
    (postcompBaseChangeSnd B S hS τ hτ bcτ V)
    (isPullback_postcompBaseChange B S hS τ hτ bcτ V)
    (postcompBaseChangeFst B S hS ρ hρ bcρ V ≫ etaleOverMap B S hS τ hτ hρ θ hθ)
    (postcompBaseChangeSnd B S hS ρ hρ bcρ V)

/-- The morphism `V ×_X R ⟶ V ×_X U` lies over `θ : R ⟶ U`. -/
@[reassoc (attr := simp)]
theorem postcompBaseChangeOverMap_fst (V : SpacesEtale B S hS X) :
    postcompBaseChangeOverMap B S hS τ hτ hρ θ hθ bcρ bcτ V ≫
        postcompBaseChangeFst B S hS τ hτ bcτ V =
      postcompBaseChangeFst B S hS ρ hρ bcρ V ≫ etaleOverMap B S hS τ hτ hρ θ hθ :=
  isPullbackOverEtaleLift_fst B S hS τ hτ _ _ _ _ _

/-- The morphism `V ×_X R ⟶ V ×_X U` lies over `V`. -/
@[reassoc (attr := simp)]
theorem postcompBaseChangeOverMap_snd (V : SpacesEtale B S hS X) :
    postcompBaseChangeOverMap B S hS τ hτ hρ θ hθ bcρ bcτ V ≫
        postcompBaseChangeSnd B S hS τ hτ bcτ V =
      postcompBaseChangeSnd B S hS ρ hρ bcρ V :=
  isPullbackOverEtaleLift_snd B S hS τ hτ _ _ _ _ _

end

end AlgebraicGeometry.Space
