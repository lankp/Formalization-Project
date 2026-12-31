/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/QuasicoherentModules.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.GroupoidInSpacesOfComposable
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.TransitionTransport

/-!
# Quasi-coherent modules on a groupoid in algebraic spaces

Let `(U, R, s, t, c)` be a groupoid in algebraic spaces over an algebraic space `A`.  A
quasi-coherent module on it is a quasi-coherent module `ℱ` on `U` with a morphism `α : t^*ℱ ⟶ s^*ℱ`
that satisfies a cocycle condition on the composable arrows and is the identity on the identity
arrows ([Stacks, Tag 0441]).

## Main definitions

* `AlgebraicGeometry.GroupoidInAlgebraicSpaces.identityArrow`: the unit `e : U ⟶ R`.
* `AlgebraicGeometry.GroupoidInAlgebraicSpaces.firstArrow`,
  `AlgebraicGeometry.GroupoidInAlgebraicSpaces.secondArrow`: the projections from the composable
  arrows.
* `AlgebraicGeometry.Space.groupoidPullbackTransition`: the inverse image of `α` along a morphism to
  `R`.
* `AlgebraicGeometry.Space.groupoidTransitionPair`: the composite of the inverse images of `α` along
  two morphisms to `R`, the source of the first being the target of the second.
* `AlgebraicGeometry.Space.groupoidTransitionComposite`: the right side of the cocycle condition.
* `AlgebraicGeometry.Space.QuasicoherentModule`, with its morphisms and the functor
  `AlgebraicGeometry.Space.QuasicoherentModule.forget` to the modules on `U`.

## Main results

* `AlgebraicGeometry.Space.groupoidPullbackTransition_naturality`,
  `AlgebraicGeometry.Space.groupoidTransitionComposite_naturality`: both sides of the cocycle
  condition are natural in the module.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 0441, 03LU, 043W, 04P9, 06K5
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory

universe v₁ u₁

/-- Three commuting squares in a row give a commuting rectangle. -/
theorem comp₃_naturality {C : Type u₁} [Category.{v₁} C] {X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Y₄ : C}
    {a : X₁ ⟶ X₂} {b : X₂ ⟶ X₃} {c : X₃ ⟶ X₄} {a' : Y₁ ⟶ Y₂} {b' : Y₂ ⟶ Y₃} {c' : Y₃ ⟶ Y₄}
    {n₁ : X₁ ⟶ Y₁} {n₂ : X₂ ⟶ Y₂} {n₃ : X₃ ⟶ Y₃} {n₄ : X₄ ⟶ Y₄}
    (h₁ : n₁ ≫ a' = a ≫ n₂) (h₂ : n₂ ≫ b' = b ≫ n₃) (h₃ : n₃ ≫ c' = c ≫ n₄) :
    n₁ ≫ comp₃ a' b' c' = comp₃ a b c ≫ n₄ := by
  simp only [comp₃_eq, Category.assoc, reassoc_of% h₁, reassoc_of% h₂, h₃]

end CategoryTheory

namespace AlgebraicGeometry

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {A : AlgebraicSpaces B S hS}

/-! ### The unit and the composition -/

namespace GroupoidInAlgebraicSpaces

/-- The first projection from the composable arrows: the arrow that is applied second. -/
abbrev firstArrow (G : GroupoidInAlgebraicSpaces B S hS A) :
    AlgebraicSpaces.fiberProduct B S hS G.source G.target ⟶ G.arrows :=
  ObjectProperty.homMk (pullback.fst G.source.hom G.target.hom)

/-- The second projection from the composable arrows: the arrow that is applied first. -/
abbrev secondArrow (G : GroupoidInAlgebraicSpaces B S hS A) :
    AlgebraicSpaces.fiberProduct B S hS G.source G.target ⟶ G.arrows :=
  ObjectProperty.homMk (pullback.snd G.source.hom G.target.hom)

/-- **Stacks 06K5.** The unit `e : U ⟶ R` of a groupoid in algebraic spaces, which sends an object
to its identity. -/
def identityArrow (G : GroupoidInAlgebraicSpaces B S hS A) : G.objects ⟶ G.arrows :=
  ObjectProperty.homMk
    (Deformation.existsUnique_identity G.toGroupoidInFunctors).exists.choose

/-- The unit at a section is the identity of the section. -/
theorem identityArrow_hom_app (G : GroupoidInAlgebraicSpaces B S hS A)
    (T : (BigFppfOver B S hS)ᵒᵖ) (x : G.objects.obj.obj T) :
    (identityArrow G).hom.app T x = G.toGroupoidInFunctors.identity T x :=
  (Deformation.existsUnique_identity G.toGroupoidInFunctors).exists.choose_spec T x

/-- The unit at a section has this section as source and target. -/
private theorem identityArrow_app_source_target (G : GroupoidInAlgebraicSpaces B S hS A)
    (T : (BigFppfOver B S hS)ᵒᵖ) (x : G.objects.obj.obj T) :
    G.source.hom.app T ((identityArrow G).hom.app T x) = x ∧
      G.target.hom.app T ((identityArrow G).hom.app T x) = x := by
  let _ := G.toGroupoidInFunctors.evaluationGroupoid T
  have h := (G.toGroupoidInFunctors.evaluationArrowEquiv T
    (show G.toGroupoidInFunctors.Evaluation T from x) x (𝟙 _)).2
  rw [Deformation.GroupoidInFunctors.evaluationArrowEquiv_id] at h
  rw [identityArrow_hom_app]
  exact h

/-- The unit is a section of the source. -/
@[simp]
theorem identityArrow_comp_source (G : GroupoidInAlgebraicSpaces B S hS A) :
    identityArrow G ≫ G.source = 𝟙 G.objects := by
  apply ObjectProperty.hom_ext
  ext T x
  exact (identityArrow_app_source_target G T x).1

/-- The unit is a section of the target. -/
@[simp]
theorem identityArrow_comp_target (G : GroupoidInAlgebraicSpaces B S hS A) :
    identityArrow G ≫ G.target = 𝟙 G.objects := by
  apply ObjectProperty.hom_ext
  ext T x
  exact (identityArrow_app_source_target G T x).2

/-- The source of the first of two composable arrows is the target of the second. -/
theorem firstArrow_comp_source (G : GroupoidInAlgebraicSpaces B S hS A) :
    firstArrow G ≫ G.source = secondArrow G ≫ G.target :=
  (AlgebraicSpaces.isPullback_fiberProduct B S hS G.source G.target).w

/-- The source of a composite is that of the second arrow. -/
@[simp]
theorem comp_comp_source (G : GroupoidInAlgebraicSpaces B S hS A) :
    G.comp ≫ G.source = secondArrow G ≫ G.source :=
  (Space.isPullback_comp_snd G).w

/-- The target of a composite is that of the first arrow. -/
@[simp]
theorem comp_comp_target (G : GroupoidInAlgebraicSpaces B S hS A) :
    G.comp ≫ G.target = firstArrow G ≫ G.target :=
  (Space.isPullback_fst_comp G).w.symm

end GroupoidInAlgebraicSpaces

namespace Space

open GroupoidInAlgebraicSpaces

/-! ### The inverse image of the transition morphism -/

/-- The inverse image of `α : t^*ℱ ⟶ s^*ℱ` along `f : X ⟶ R`, as a morphism from `(f ≫ t)^*ℱ` to
`(f ≫ s)^*ℱ`. -/
def groupoidPullbackTransition (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {A : AlgebraicSpaces B S hS} (G : GroupoidInAlgebraicSpaces B S hS A)
    (F : Modules.{u, u} B S hS G.objects.1 G.objects.2)
    (α : (modulePullback B S hS G.target).obj F ⟶ (modulePullback B S hS G.source).obj F)
    {X : AlgebraicSpaces B S hS} (f : X ⟶ G.arrows) :
    (modulePullback B S hS (f ≫ G.target)).obj F ⟶
      (modulePullback B S hS (f ≫ G.source)).obj F :=
  ((modulePullbackCompIso B S hS f G.target).app F).inv ≫
    (modulePullback B S hS f).map α ≫
    ((modulePullbackCompIso B S hS f G.source).app F).hom

/-- The inverse image of the transition morphism is natural in the module. -/
@[reassoc]
theorem groupoidPullbackTransition_naturality (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {A : AlgebraicSpaces B S hS}
    (G : GroupoidInAlgebraicSpaces B S hS A)
    {M N : Modules.{u, u} B S hS G.objects.1 G.objects.2}
    {α : (modulePullback B S hS G.target).obj M ⟶ (modulePullback B S hS G.source).obj M}
    {β : (modulePullback B S hS G.target).obj N ⟶ (modulePullback B S hS G.source).obj N}
    (φ : M ⟶ N)
    (hφ : α ≫ (modulePullback B S hS G.source).map φ =
      (modulePullback B S hS G.target).map φ ≫ β)
    {X : AlgebraicSpaces B S hS} (f : X ⟶ G.arrows) :
    (modulePullback B S hS (f ≫ G.target)).map φ ≫
        groupoidPullbackTransition B S hS G N β f =
      groupoidPullbackTransition B S hS G M α f ≫
        (modulePullback B S hS (f ≫ G.source)).map φ := by
  simp only [groupoidPullbackTransition, Iso.app_inv, Iso.app_hom, Category.assoc]
  rw [NatTrans.naturality_assoc]
  rw [Functor.comp_map, ← Functor.map_comp_assoc, ← hφ, Functor.map_comp]
  simp only [Category.assoc]
  exact congrArg (_ ≫ _ ≫ ·) ((modulePullbackCompIso B S hS f G.source).hom.naturality φ)

/-- `groupoidPullbackTransition` is `transitionReindex` for the target and the source. -/
theorem groupoidPullbackTransition_eq_transitionReindex (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {A : AlgebraicSpaces B S hS} (G : GroupoidInAlgebraicSpaces B S hS A)
    (F : Modules.{u, u} B S hS G.objects.1 G.objects.2)
    (α : (modulePullback B S hS G.target).obj F ⟶ (modulePullback B S hS G.source).obj F)
    {X : AlgebraicSpaces B S hS} (f : X ⟶ G.arrows) :
    groupoidPullbackTransition B S hS G F α f =
      transitionReindex B S hS (U := G.objects) (V := G.arrows) F α f :=
  rfl

section Pair

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {A : AlgebraicSpaces B S hS} (G : GroupoidInAlgebraicSpaces B S hS A)

/-- The composite of the inverse images of `α` along `a` and `b`, where the source of `a` is the
target of `b`. -/
def groupoidTransitionPair (F : Modules.{u, u} B S hS G.objects.1 G.objects.2)
    (α : (modulePullback B S hS G.target).obj F ⟶ (modulePullback B S hS G.source).obj F)
    {P : AlgebraicSpaces B S hS} (a b : P ⟶ G.arrows)
    (h : a ≫ G.source = b ≫ G.target) :
    (modulePullback B S hS (a ≫ G.target)).obj F ⟶
      (modulePullback B S hS (b ≫ G.source)).obj F :=
  comp₃ (groupoidPullbackTransition B S hS G F α a) (pullbackTransport F h)
    (groupoidPullbackTransition B S hS G F α b)

private theorem groupoidTransitionPair_eq₃
    (F : Modules.{u, u} B S hS G.objects.1 G.objects.2)
    (α : (modulePullback B S hS G.target).obj F ⟶ (modulePullback B S hS G.source).obj F)
    {P : AlgebraicSpaces B S hS} (a b : P ⟶ G.arrows)
    (h : a ≫ G.source = b ≫ G.target) :
    groupoidTransitionPair B S hS G F α a b h =
      comp₃ (groupoidPullbackTransition B S hS G F α a) (pullbackTransport F h)
        (groupoidPullbackTransition B S hS G F α b) :=
  rfl

/-- The composite of two inverse images is natural in the module. -/
theorem groupoidTransitionPair_naturality
    {M N : Modules.{u, u} B S hS G.objects.1 G.objects.2}
    {α : (modulePullback B S hS G.target).obj M ⟶ (modulePullback B S hS G.source).obj M}
    {β : (modulePullback B S hS G.target).obj N ⟶ (modulePullback B S hS G.source).obj N}
    (φ : M ⟶ N)
    (hφ : α ≫ (modulePullback B S hS G.source).map φ =
      (modulePullback B S hS G.target).map φ ≫ β)
    {P : AlgebraicSpaces B S hS} (a b : P ⟶ G.arrows)
    (h : a ≫ G.source = b ≫ G.target) :
    (modulePullback B S hS (a ≫ G.target)).map φ ≫
        groupoidTransitionPair B S hS G N β a b h =
      groupoidTransitionPair B S hS G M α a b h ≫
        (modulePullback B S hS (b ≫ G.source)).map φ := by
  rw [groupoidTransitionPair_eq₃, groupoidTransitionPair_eq₃]
  exact comp₃_naturality (groupoidPullbackTransition_naturality B S hS G φ hφ a)
    (pullbackTransport_naturality φ h)
    (groupoidPullbackTransition_naturality B S hS G φ hφ b)

end Pair

/-- The right side of the cocycle condition: the composite of the inverse images of `α` along the
two projections from the composable arrows, as a morphism from `(c ≫ t)^*ℱ` to `(c ≫ s)^*ℱ`. -/
def groupoidTransitionComposite (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {A : AlgebraicSpaces B S hS} (G : GroupoidInAlgebraicSpaces B S hS A)
    (F : Modules.{u, u} B S hS G.objects.1 G.objects.2)
    (α : (modulePullback B S hS G.target).obj F ⟶ (modulePullback B S hS G.source).obj F) :
    (modulePullback B S hS (G.comp ≫ G.target)).obj F ⟶
      (modulePullback B S hS (G.comp ≫ G.source)).obj F :=
  comp₃ (pullbackTransport F (comp_comp_target G))
    (groupoidTransitionPair B S hS G F α (firstArrow G) (secondArrow G)
      (firstArrow_comp_source G))
    (pullbackTransport F (comp_comp_source G).symm)

private theorem groupoidTransitionComposite_eq₃ (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {A : AlgebraicSpaces B S hS}
    (G : GroupoidInAlgebraicSpaces B S hS A)
    (F : Modules.{u, u} B S hS G.objects.1 G.objects.2)
    (α : (modulePullback B S hS G.target).obj F ⟶ (modulePullback B S hS G.source).obj F) :
    groupoidTransitionComposite B S hS G F α =
      comp₃ (pullbackTransport F (comp_comp_target G))
        (groupoidTransitionPair B S hS G F α (firstArrow G) (secondArrow G)
          (firstArrow_comp_source G))
        (pullbackTransport F (comp_comp_source G).symm) :=
  rfl

/-- The right side of the cocycle condition is natural in the module. -/
theorem groupoidTransitionComposite_naturality (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {A : AlgebraicSpaces B S hS}
    (G : GroupoidInAlgebraicSpaces B S hS A)
    {M N : Modules.{u, u} B S hS G.objects.1 G.objects.2}
    {α : (modulePullback B S hS G.target).obj M ⟶ (modulePullback B S hS G.source).obj M}
    {β : (modulePullback B S hS G.target).obj N ⟶ (modulePullback B S hS G.source).obj N}
    (φ : M ⟶ N)
    (hφ : α ≫ (modulePullback B S hS G.source).map φ =
      (modulePullback B S hS G.target).map φ ≫ β) :
    (modulePullback B S hS (G.comp ≫ G.target)).map φ ≫
        groupoidTransitionComposite B S hS G N β =
      groupoidTransitionComposite B S hS G M α ≫
        (modulePullback B S hS (G.comp ≫ G.source)).map φ := by
  rw [groupoidTransitionComposite_eq₃, groupoidTransitionComposite_eq₃]
  exact comp₃_naturality (pullbackTransport_naturality φ (comp_comp_target G))
    (groupoidTransitionPair_naturality B S hS G φ hφ (firstArrow G) (secondArrow G)
      (firstArrow_comp_source G))
    (pullbackTransport_naturality φ (comp_comp_source G).symm)

/-- `groupoidTransitionComposite` is `transitionComposite` for the target, the source and the
composition. -/
theorem groupoidTransitionComposite_eq (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {A : AlgebraicSpaces B S hS}
    (G : GroupoidInAlgebraicSpaces B S hS A)
    (F : Modules.{u, u} B S hS G.objects.1 G.objects.2)
    (α : (modulePullback B S hS G.target).obj F ⟶ (modulePullback B S hS G.source).obj F) :
    groupoidTransitionComposite B S hS G F α =
      transitionComposite B S hS (U := G.objects) (V := G.arrows) F α
        (firstArrow G) (secondArrow G) G.comp
        (comp_comp_target G) (firstArrow_comp_source G) (comp_comp_source G) :=
  rfl

/-! ### Quasi-coherent modules on a groupoid -/

variable (B S hS)

/-- **Stacks 0441.** A quasi-coherent module on a groupoid in algebraic spaces `(U, R, s, t, c)`: a
quasi-coherent module `ℱ` on `U` with a morphism `α : t^*ℱ ⟶ s^*ℱ` that satisfies the cocycle
condition on the composable arrows and is the identity on the unit. -/
@[stacks 0441]
structure QuasicoherentModule (G : GroupoidInAlgebraicSpaces B S hS A) where
  /-- The quasi-coherent module on the objects. -/
  F : QuasicoherentSheaves.{u, u} B S hS G.objects.obj G.objects.property
  /-- The transition morphism. -/
  alpha : (modulePullback B S hS G.target).obj F.obj ⟶
    (modulePullback B S hS G.source).obj F.obj
  /-- The inverse image of the transition morphism along the composition is the composite of those
  along the projections. -/
  cocycle :
    groupoidPullbackTransition B S hS G F.obj alpha G.comp =
      groupoidTransitionComposite B S hS G F.obj alpha
  /-- The inverse image of the transition morphism along the unit is the identity. -/
  unit :
    groupoidPullbackTransition B S hS G F.obj alpha (identityArrow G) =
      pullbackTransport F.obj
        ((identityArrow_comp_target G).trans (identityArrow_comp_source G).symm)

namespace QuasicoherentModule

variable {B S hS} {G : GroupoidInAlgebraicSpaces B S hS A}

/-- A morphism of quasi-coherent modules on a groupoid: a morphism of the modules on `U` that
commutes with the transition morphisms. -/
@[ext]
structure Hom (M N : QuasicoherentModule B S hS G) where
  /-- The morphism of modules on the objects. -/
  hom : M.F.obj ⟶ N.F.obj
  /-- It commutes with the transition morphisms. -/
  comm : M.alpha ≫ (modulePullback B S hS G.source).map hom =
    (modulePullback B S hS G.target).map hom ≫ N.alpha

/-- The category of quasi-coherent modules on a groupoid in algebraic spaces. -/
instance : Category (QuasicoherentModule B S hS G) where
  Hom := Hom
  id M := { hom := 𝟙 M.F.obj, comm := by simp }
  comp f g :=
    { hom := f.hom ≫ g.hom
      comm := by
        rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, f.comm, Category.assoc,
          g.comm, ← Category.assoc] }
  id_comp f := by ext; simp
  comp_id f := by ext; simp
  assoc f g h := by ext; simp

/-- The functor from the quasi-coherent modules on a groupoid to the modules on its objects. -/
@[implicit_reducible]
def forget (G : GroupoidInAlgebraicSpaces B S hS A) :
    QuasicoherentModule B S hS G ⥤ Modules.{u, u} B S hS G.objects.1 G.objects.2 where
  obj M := M.F.obj
  map f := f.hom

/-- The functor `forget` sends a quasi-coherent module to its module on the objects. -/
@[simp]
theorem forget_obj (G : GroupoidInAlgebraicSpaces B S hS A)
    (M : QuasicoherentModule B S hS G) : (forget G).obj M = M.F.obj := rfl

/-- The functor `forget` sends a morphism to its morphism of modules on the objects. -/
@[simp]
theorem forget_map (G : GroupoidInAlgebraicSpaces B S hS A)
    {M N : QuasicoherentModule B S hS G} (f : M ⟶ N) : (forget G).map f = f.hom := rfl

end QuasicoherentModule

end Space

end AlgebraicGeometry

end
