/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleModulePushforwardUnitLaws.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardCompIsoAssoc
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The unit laws for the direct image of modules

The isomorphisms $g_*f_* ≅ (g ∘ f)_*$ on modules on the small étale sites are associative. If
$(id_X)_*$ is isomorphic to the identity functor for every $X$, there are such isomorphisms for
which the two unit laws hold.

## Main definitions

* `CategoryTheory.Functor.idIsoOfCompIso`: for an endofunctor $P$ with isomorphisms $P ∘ P ≅ P$ and
  $P ≅ id$, the isomorphism $P ≅ id$ compatible with the first.
* `AlgebraicGeometry.Space.modulePushforwardCoherenceOfIdIso`: the direct image as a pseudofunctor,
  from isomorphisms of $(id_X)_*$ with the identity.

## Main results

* `CategoryTheory.Functor.compIso_eq_isoWhiskerRight_idIsoOfCompIso`: the first unit law.
* `CategoryTheory.Functor.compIso_eq_isoWhiskerLeft_idIsoOfCompIso`: the second unit law.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

namespace CategoryTheory.Functor

universe v₁ v₂ u₁ u₂

variable {A : Type u₁} [Category.{v₁} A] {C : Type u₂} [Category.{v₂} C]

/-- An endofunctor $P$ sends the component at $M$ of an isomorphism of $P$ with the identity to the
component at $P(M)$. -/
theorem map_app_of_isoToId {P : A ⥤ A} (v : P ≅ 𝟭 A) (M : A) :
    P.map (v.hom.app M) = v.hom.app (P.obj M) := by
  have h := v.hom.naturality (v.hom.app M)
  simp only [Functor.id_map] at h
  exact (cancel_mono (v.hom.app M)).1 h

/-- Let `m` be an isomorphism $P ∘ P ≅ P$ and `v` an isomorphism $P ≅ id$. The isomorphism $P ≅ id$
that induces `m`. -/
def idIsoOfCompIso {P : A ⥤ A} (m : P ⋙ P ≅ P) (v : P ≅ 𝟭 A) : P ≅ 𝟭 A :=
  (leftUnitor P).symm ≪≫ (isoWhiskerRight v P).symm ≪≫ m ≪≫ v

/-- The components of `CategoryTheory.Functor.idIsoOfCompIso`. -/
theorem idIsoOfCompIso_hom_app {P : A ⥤ A} (m : P ⋙ P ≅ P) (v : P ≅ 𝟭 A) (M : A) :
    (idIsoOfCompIso m v).hom.app M =
      P.map (v.inv.app M) ≫ m.hom.app M ≫ v.hom.app M := by
  simp [idIsoOfCompIso]

/-- Let `c` be an isomorphism of $F ∘ P$ with $F$ whose component at $P(M)$ is the image under $F$
of the component of `m` at $M$. Then `c` is induced by the isomorphism of $P$ with the identity
given by `m`. -/
theorem compIso_eq_isoWhiskerRight_idIsoOfCompIso {P : A ⥤ A} {F : A ⥤ C} (m : P ⋙ P ≅ P)
    (c : P ⋙ F ≅ F) (v : P ≅ 𝟭 A)
    (hc : ∀ M, c.hom.app (P.obj M) = F.map (m.hom.app M)) :
    c = isoWhiskerRight (idIsoOfCompIso m v) F ≪≫ leftUnitor F := by
  refine Iso.ext (NatTrans.ext (funext fun M ↦ ?_))
  have hnat := c.hom.naturality (v.hom.app M)
  simp only [Functor.comp_map, hc M] at hnat
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.leftUnitor_hom_app, idIsoOfCompIso_hom_app, F.map_comp]
  rw [← hnat, ← Category.assoc, ← F.map_comp, ← P.map_comp]
  simp

/-- Let `d` be an isomorphism of $Q ∘ F$ with $F$ such that the component of `m` at $F(M)$ is the
image under $Q$ of the component of `d` at $M$. Then `d` is induced by the isomorphism of $Q$ with
the identity given by `m`. -/
theorem compIso_eq_isoWhiskerLeft_idIsoOfCompIso {Q : C ⥤ C} {F : A ⥤ C} (m : Q ⋙ Q ≅ Q)
    (d : F ⋙ Q ≅ F) (v : Q ≅ 𝟭 C)
    (hd : ∀ M, m.hom.app (F.obj M) = Q.map (d.hom.app M)) :
    d = isoWhiskerLeft F (idIsoOfCompIso m v) ≪≫ rightUnitor F := by
  refine Iso.ext (NatTrans.ext (funext fun M ↦ ?_))
  have hnat := v.hom.naturality (d.hom.app M)
  simp only [Functor.id_map, Functor.comp_obj] at hnat
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Functor.rightUnitor_hom_app, idIsoOfCompIso_hom_app, hd M]
  rw [hnat, ← map_app_of_isoToId v (F.obj M), ← Category.assoc, ← Q.map_comp]
  simp

/-- Let `P` and `Q` be isomorphisms of $q ∘ p$ with $p$ and of $r ∘ q$ with $r$ that satisfy the
associativity law with the same last factors. Then $r$ sends the components of `P` to the components
of `Q`. -/
private theorem map_app_eq_of_cocycle {B₀ B₁ B₂ : Type*} [Category B₀] [Category B₁] [Category B₂]
    {p : B₀ ⥤ B₁} {q : B₁ ⥤ B₁} {r : B₁ ⥤ B₂} {pqr : B₀ ⥤ B₂} (P : p ⋙ q ≅ p) (Q : q ⋙ r ≅ r)
    {c c' : p ⋙ r ≅ pqr} (h : isoWhiskerLeft p Q ≪≫ c = (associator p q r).symm ≪≫
      isoWhiskerRight P r ≪≫ c') (hc : c' = c) (N : B₀) :
    r.map (P.hom.app N) = Q.hom.app (p.obj N) := by
  subst hc
  have key := Functor.cocycle_app_of_iso P Q c' c' h N
  exact (cancel_mono _).1 (by simpa only [Iso.app_hom] using key)

end CategoryTheory.Functor

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- The isomorphism $f_*(id_X)_* ≅ f_*$ at the direct image of $M$ along the identity is the image
under $f_*$ of the isomorphism $(id_X)_*(id_X)_* ≅ (id_X)_*$ at $M$. -/
theorem modulePushforwardCompIso_id_comp_app (f : X ⟶ Y)
    (M : Modules.{u, u} B S hS X.1 X.2) :
    (modulePushforwardCompIso B S hS (𝟙 X) f).hom.app
        ((modulePushforward B S hS (𝟙 X)).obj M) =
      (modulePushforward B S hS f).map
        ((modulePushforwardCompIso B S hS (𝟙 X) (𝟙 X)).hom.app M) := by
  exact (map_app_eq_of_cocycle (modulePushforwardCompIso B S hS (𝟙 X) (𝟙 X))
    (modulePushforwardCompIso B S hS (𝟙 X) f)
    (modulePushforwardCompIso_assoc B S hS (𝟙 X) (𝟙 X) f) rfl M).symm

/-- The isomorphism $(id_Y)_*(id_Y)_* ≅ (id_Y)_*$ at $f_*M$ is the image under $(id_Y)_*$ of the
isomorphism $(id_Y)_*f_* ≅ f_*$ at $M$. -/
theorem modulePushforwardCompIso_comp_id_app (f : X ⟶ Y)
    (M : Modules.{u, u} B S hS X.1 X.2) :
    (modulePushforwardCompIso B S hS (𝟙 Y) (𝟙 Y)).hom.app
        ((modulePushforward B S hS f).obj M) =
      (modulePushforward B S hS (𝟙 Y)).map
        ((modulePushforwardCompIso B S hS f (𝟙 Y)).hom.app M) := by
  exact (map_app_eq_of_cocycle (modulePushforwardCompIso B S hS f (𝟙 Y))
    (modulePushforwardCompIso B S hS (𝟙 Y) (𝟙 Y))
    (modulePushforwardCompIso_assoc B S hS f (𝟙 Y) (𝟙 Y)) rfl M).symm

/-- Isomorphisms of $(id_X)_*$ with the identity for all $X$ make the direct image of modules a
pseudofunctor. -/
def modulePushforwardCoherenceOfIdIso
    (v : ∀ X : AlgebraicSpaces B S hS,
      modulePushforward B S hS (𝟙 X) ≅ 𝟭 (Modules.{u, u} B S hS X.1 X.2)) :
    ModulePushforwardCoherence B S hS where
  idIso X :=
    Functor.idIsoOfCompIso (modulePushforwardCompIso B S hS (𝟙 X) (𝟙 X)) (v X)
  assoc f g h := modulePushforwardCompIso_assoc B S hS f g h
  id_comp {X _Y} f :=
    Functor.compIso_eq_isoWhiskerRight_idIsoOfCompIso
      (modulePushforwardCompIso B S hS (𝟙 X) (𝟙 X))
      (modulePushforwardCompIso B S hS (𝟙 X) f) (v X)
      (modulePushforwardCompIso_id_comp_app B S hS f)
  comp_id {_X Y} f :=
    Functor.compIso_eq_isoWhiskerLeft_idIsoOfCompIso
      (modulePushforwardCompIso B S hS (𝟙 Y) (𝟙 Y))
      (modulePushforwardCompIso B S hS f (𝟙 Y)) (v Y)
      (modulePushforwardCompIso_comp_id_app B S hS f)

end AlgebraicGeometry.Space

end
