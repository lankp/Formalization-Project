/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleModulePullbackAssoc.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp

/-!
# Associativity of the pullback of modules

## Main definitions

* `AlgebraicGeometry.Space.modulePullbackReindex`: the pullback along `f` of a morphism `a^*M ⟶
  b^*M`, as a morphism `(f ≫ a)^*M ⟶ (f ≫ b)^*M`.
* `AlgebraicGeometry.Space.modulePullbackFlatten`: a morphism `a^*f^*M ⟶ b^*f^*M`, as a morphism `(a
  ≫ f)^*M ⟶ (b ≫ f)^*M`.
* `AlgebraicGeometry.Space.modulePullbackUnflatten`: a morphism `(a ≫ f)^*M ⟶ (b ≫ f)^*M`, as a
  morphism `a^*f^*M ⟶ b^*f^*M`.

## Main results

* `CategoryTheory.Adjunction.natTrans_ext`: two natural transformations from a left adjoint are
  equal if their transposes are.
* `CategoryTheory.Adjunction.leftAdjointUniq_hom_ofNatIsoRight`: the isomorphism of two left
  adjoints does not change if the right adjoint is replaced by an isomorphic one.
* `CategoryTheory.Iso.inv_comp_inv_eq`: if `a ≪≫ b = c ≪≫ d`, then the compositions of the inverses
  are equal.
* `AlgebraicGeometry.Space.modulePullbackReindex_eqToHom`: the map `modulePullbackReindex` sends the
  identification of an equality `a = b` to that of `f ≫ a = f ≫ b`.
* `AlgebraicGeometry.Space.modulePullbackFlatten_eqToHom`: the map `modulePullbackFlatten` sends the
  identification of an equality `a = b` to that of `a ≫ f = b ≫ f`.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Adjunction

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

/-- Two natural transformations from a left adjoint are equal if their transposes are. -/
theorem natTrans_ext {L₁ L₂ : C ⥤ D} {R : D ⥤ C} (adj : L₁ ⊣ R) {τ σ : L₁ ⟶ L₂}
    (h : ∀ A, adj.unit.app A ≫ R.map (τ.app A) = adj.unit.app A ≫ R.map (σ.app A)) :
    τ = σ := by
  ext A
  exact (adj.homEquiv A (L₂.obj A)).injective
    (by rw [adj.homEquiv_unit, adj.homEquiv_unit]; exact h A)

/-- The isomorphism of two left adjoints, followed by a left adjoint, is that of the compositions.
-/
theorem whiskerRight_leftAdjointUniq_hom {F F' : C ⥤ D} {G : D ⥤ C} (adj1 : F ⊣ G)
    (adj2 : F' ⊣ G) {L : D ⥤ E} {R : E ⥤ D} (adjL : L ⊣ R) :
    Functor.whiskerRight (leftAdjointUniq adj1 adj2).hom L =
      (leftAdjointUniq (adj1.comp adjL) (adj2.comp adjL)).hom := by
  refine natTrans_ext (adj1.comp adjL) fun A ↦ ?_
  rw [unit_leftAdjointUniq_hom_app]
  simp only [comp_unit_app, Functor.comp_map, Functor.whiskerRight_app, Category.assoc,
    ← Functor.map_comp]
  rw [adjL.unit_naturality]
  simp only [Functor.map_comp, ← Category.assoc, unit_leftAdjointUniq_hom_app]

/-- The isomorphism of two left adjoints, preceded by a left adjoint, is that of the compositions.
-/
theorem whiskerLeft_leftAdjointUniq_hom {F F' : D ⥤ E} {G : E ⥤ D} (adj1 : F ⊣ G)
    (adj2 : F' ⊣ G) {L : C ⥤ D} {R : D ⥤ C} (adjL : L ⊣ R) :
    Functor.whiskerLeft L (leftAdjointUniq adj1 adj2).hom =
      (leftAdjointUniq (adjL.comp adj1) (adjL.comp adj2)).hom := by
  refine natTrans_ext (adjL.comp adj1) fun A ↦ ?_
  rw [unit_leftAdjointUniq_hom_app]
  simp only [comp_unit_app, Functor.comp_map, Functor.whiskerLeft_app, Category.assoc,
    ← Functor.map_comp, unit_leftAdjointUniq_hom_app]

/-- The isomorphism of two left adjoints does not change if the right adjoint is replaced by an
isomorphic one. -/
theorem leftAdjointUniq_hom_ofNatIsoRight {F F' : C ⥤ D} {G G' : D ⥤ C} (adj1 : F ⊣ G)
    (adj2 : F' ⊣ G) (i : G ≅ G') :
    (leftAdjointUniq (adj1.ofNatIsoRight i) (adj2.ofNatIsoRight i)).hom =
      (leftAdjointUniq adj1 adj2).hom := by
  refine natTrans_ext (adj1.ofNatIsoRight i) fun A ↦ ?_
  rw [unit_leftAdjointUniq_hom_app]
  simp only [ofNatIsoRight_unit, NatTrans.comp_app, Functor.whiskerLeft_app, Category.assoc]
  rw [← i.hom.naturality, ← Category.assoc, unit_leftAdjointUniq_hom_app]

end CategoryTheory.Adjunction

namespace CategoryTheory.Iso

universe v u

variable {C : Type u} [Category.{v} C]

/-- If `a ≪≫ b = c ≪≫ d`, then the compositions of the inverses are equal. -/
theorem inv_comp_inv_eq {A B₁ B₂ D : C} (a : A ≅ B₁) (b : B₁ ≅ D) (c : A ≅ B₂) (d : B₂ ≅ D)
    (h : a.hom ≫ b.hom = c.hom ≫ d.hom) : b.inv ≫ a.inv = d.inv ≫ c.inv :=
  congrArg Iso.inv (Iso.ext (α := a ≪≫ b) (β := c ≪≫ d) h)

end CategoryTheory.Iso

namespace AlgebraicGeometry.Space

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {V W X Y Z : AlgebraicSpaces B S hS}

/-- The pullback along `f` of a morphism `a^*M ⟶ b^*M`, as a morphism `(f ≫ a)^*M ⟶ (f ≫ b)^*M`. -/
def modulePullbackReindex (f : X ⟶ Y) {a b : Y ⟶ Z} {M : Modules.{u, u} B S hS Z.1 Z.2}
    (α : (modulePullback B S hS a).obj M ⟶ (modulePullback B S hS b).obj M) :
    (modulePullback B S hS (f ≫ a)).obj M ⟶ (modulePullback B S hS (f ≫ b)).obj M :=
  (modulePullbackCompIso B S hS f a).inv.app M ≫ (modulePullback B S hS f).map α ≫
    (modulePullbackCompIso B S hS f b).hom.app M

/-- A morphism `a^*f^*M ⟶ b^*f^*M`, as a morphism `(a ≫ f)^*M ⟶ (b ≫ f)^*M`. -/
def modulePullbackFlatten (f : Y ⟶ Z) {a b : X ⟶ Y} {M : Modules.{u, u} B S hS Z.1 Z.2}
    (α : (modulePullback B S hS a).obj ((modulePullback B S hS f).obj M) ⟶
      (modulePullback B S hS b).obj ((modulePullback B S hS f).obj M)) :
    (modulePullback B S hS (a ≫ f)).obj M ⟶ (modulePullback B S hS (b ≫ f)).obj M :=
  (modulePullbackCompIso B S hS a f).inv.app M ≫ α ≫
    (modulePullbackCompIso B S hS b f).hom.app M

/-- A morphism `(a ≫ f)^*M ⟶ (b ≫ f)^*M`, as a morphism `a^*f^*M ⟶ b^*f^*M`. -/
def modulePullbackUnflatten (f : Y ⟶ Z) {a b : X ⟶ Y} {M : Modules.{u, u} B S hS Z.1 Z.2}
    (φ : (modulePullback B S hS (a ≫ f)).obj M ⟶ (modulePullback B S hS (b ≫ f)).obj M) :
    (modulePullback B S hS a).obj ((modulePullback B S hS f).obj M) ⟶
      (modulePullback B S hS b).obj ((modulePullback B S hS f).obj M) :=
  (modulePullbackCompIso B S hS a f).hom.app M ≫ φ ≫
    (modulePullbackCompIso B S hS b f).inv.app M

/-- The map `modulePullbackFlatten` is a left inverse of `modulePullbackUnflatten`. -/
theorem modulePullbackFlatten_unflatten (f : Y ⟶ Z) {a b : X ⟶ Y}
    {M : Modules.{u, u} B S hS Z.1 Z.2}
    (φ : (modulePullback B S hS (a ≫ f)).obj M ⟶ (modulePullback B S hS (b ≫ f)).obj M) :
    modulePullbackFlatten f (modulePullbackUnflatten f φ) = φ := by
  simp [modulePullbackFlatten, modulePullbackUnflatten]

/-- The map `modulePullbackUnflatten` is a left inverse of `modulePullbackFlatten`. -/
theorem modulePullbackUnflatten_flatten (f : Y ⟶ Z) {a b : X ⟶ Y}
    {M : Modules.{u, u} B S hS Z.1 Z.2}
    (α : (modulePullback B S hS a).obj ((modulePullback B S hS f).obj M) ⟶
      (modulePullback B S hS b).obj ((modulePullback B S hS f).obj M)) :
    modulePullbackUnflatten f (modulePullbackFlatten f α) = α := by
  simp [modulePullbackFlatten, modulePullbackUnflatten]

/-- The map `modulePullbackReindex` is compatible with composition. -/
theorem modulePullbackReindex_comp_morphism (f : X ⟶ Y) {a b c : Y ⟶ Z}
    {M : Modules.{u, u} B S hS Z.1 Z.2}
    (α : (modulePullback B S hS a).obj M ⟶ (modulePullback B S hS b).obj M)
    (β : (modulePullback B S hS b).obj M ⟶ (modulePullback B S hS c).obj M) :
    modulePullbackReindex f (α ≫ β) =
      modulePullbackReindex f α ≫ modulePullbackReindex f β := by
  simp [modulePullbackReindex, Category.assoc]

/-- The map `modulePullbackFlatten` is compatible with composition. -/
theorem modulePullbackFlatten_comp_morphism (f : Y ⟶ Z) {a b c : X ⟶ Y}
    {M : Modules.{u, u} B S hS Z.1 Z.2}
    (α : (modulePullback B S hS a).obj ((modulePullback B S hS f).obj M) ⟶
      (modulePullback B S hS b).obj ((modulePullback B S hS f).obj M))
    (β : (modulePullback B S hS b).obj ((modulePullback B S hS f).obj M) ⟶
      (modulePullback B S hS c).obj ((modulePullback B S hS f).obj M)) :
    modulePullbackFlatten f (α ≫ β) =
      modulePullbackFlatten f α ≫ modulePullbackFlatten f β := by
  simp [modulePullbackFlatten, Category.assoc]

/-- The map `modulePullbackFlatten` is injective. -/
theorem modulePullbackFlatten_injective (f : Y ⟶ Z) {a b : X ⟶ Y}
    {M : Modules.{u, u} B S hS Z.1 Z.2} :
    Function.Injective
      (modulePullbackFlatten (B := B) (S := S) (hS := hS) f (a := a) (b := b) (M := M)) := by
  intro α β h
  simpa only [modulePullbackFlatten, cancel_epi, cancel_mono] using h

/-- The map `modulePullbackReindex` sends the identification of an equality `a = b` to that of `f ≫
a = f ≫ b`. -/
theorem modulePullbackReindex_eqToHom (f : X ⟶ Y) {a b : Y ⟶ Z}
    (M : Modules.{u, u} B S hS Z.1 Z.2) (h : a = b) :
    modulePullbackReindex f
        (eqToHom (congrArg (fun k : Y ⟶ Z ↦ (modulePullback B S hS k).obj M) h)) =
      eqToHom (congrArg (fun k : X ⟶ Z ↦ (modulePullback B S hS k).obj M)
        (congrArg (f ≫ ·) h)) := by
  subst h
  simp [modulePullbackReindex]

/-- The map `modulePullbackFlatten` sends the identification of an equality `a = b` to that of `a ≫
f = b ≫ f`. -/
theorem modulePullbackFlatten_eqToHom (f : Y ⟶ Z) {a b : X ⟶ Y}
    (M : Modules.{u, u} B S hS Z.1 Z.2) (h : a = b) :
    modulePullbackFlatten f
        (eqToHom (congrArg (fun k : X ⟶ Y ↦
          (modulePullback B S hS k).obj ((modulePullback B S hS f).obj M)) h)) =
      eqToHom (congrArg (fun k : X ⟶ Z ↦ (modulePullback B S hS k).obj M)
        (congrArg (· ≫ f) h)) := by
  subst h
  simp [modulePullbackFlatten]

end AlgebraicGeometry.Space

end
