/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/AffineTransition.lean,
StacksFrontier/AlgebraicGeometry/Limits/DescendingAffineOpens.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Preliminaries.Tags.StacksAttribute

/-!
# Limits of affine schemes and descending families of affine opens

A diagram of affine schemes has the spectrum of the colimit of the rings of global sections as its
limit. So a descending family of nonempty affine opens has a common point.

## Main definitions

* `AlgebraicGeometry.Scheme.affineLimitCone`: the limit cone.

## Main results

* `AlgebraicGeometry.Scheme.exists_mem_of_directed_isAffineOpen`: the common point of a directed
  family.
* `AlgebraicGeometry.Scheme.exists_mem_iInter_of_antitone_isAffineOpen`: the case of a sequence.

## References

* [Stacks Project, Tag 01YW](https://stacks.math.columbia.edu/tag/01YW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme

variable {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u}) [∀ i, IsAffine (D.obj i)]

/-- The limit cone of a diagram of affine schemes, with apex the spectrum of the colimit of the
rings of global sections. -/
@[stacks 01YW,
  sga "4 VII 5.1" "all schemes affine"]
noncomputable def affineLimitCone : LimitCone D :=
  letI e : D ⟶ (D ⋙ Scheme.Γ.rightOp) ⋙ Scheme.Spec := Functor.whiskerLeft D ΓSpec.adjunction.unit
  haveI (i : I) : IsIso (e.app i) := IsAffine.affine
  haveI : IsIso e := NatIso.isIso_of_isIso_app e
  ⟨_, (IsLimit.postcomposeInvEquiv (asIso e) _).symm
    (isLimitOfPreserves Scheme.Spec (limit.isLimit (D ⋙ Scheme.Γ.rightOp)))⟩

add_to_stacks 01YV "the construction of the limit when all the schemes of the system are affine: \
the limit cone is `Spec` of the colimit of the rings of global sections (Lemma 01YW)"
  AlgebraicGeometry.Scheme.affineLimitCone
end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme

variable {U : Scheme.{u}} {ι : Type u} [Preorder ι]

/-- The inverse system of the members of an antitone family of opens of `U`, indexed by the opposite
of the index preorder, with the inclusions as transition morphisms. -/
private noncomputable def descendingOpensDiagram (V : ι → U.Opens) (hV : Antitone V) :
    ιᵒᵖ ⥤ Scheme.{u} where
  obj i := (V i.unop : Scheme.{u})
  map {_ _} f := U.homOfLE (hV (leOfHom f.unop))
  map_id _ := Scheme.homOfLE_rfl _ _
  map_comp {_ _ _} _ _ := (U.homOfLE_homOfLE _ _).symm

/-- The open immersion of a member of the system into `U`. -/
private def descendingOpensDiagramι (V : ι → U.Opens) (hV : Antitone V) (i : ιᵒᵖ) :
    (descendingOpensDiagram V hV).obj i ⟶ U := (V i.unop).ι

private theorem descendingOpensDiagram_map_ι (V : ι → U.Opens) (hV : Antitone V) {i j : ιᵒᵖ}
    (f : i ⟶ j) : (descendingOpensDiagram V hV).map f ≫ descendingOpensDiagramι V hV j
      = descendingOpensDiagramι V hV i :=
  U.homOfLE_ι (hV (leOfHom f.unop))

private theorem range_descendingOpensDiagramι (V : ι → U.Opens) (hV : Antitone V) (i : ι) :
    Set.range (descendingOpensDiagramι V hV (Opposite.op i)).base = (V i : Set U) :=
  Scheme.Opens.range_ι (V i)

/-- A nonempty family of nonempty affine opens of a scheme `U`, antitone in a directed index
preorder, has a point of `U` in every member. -/
theorem exists_mem_of_directed_isAffineOpen [Nonempty ι] [IsDirected ι (· ≤ ·)]
    (V : ι → U.Opens) (hanti : Antitone V) (haff : ∀ i, IsAffineOpen (V i))
    (hne : ∀ i, (V i : Set U).Nonempty) : ∃ x : U, ∀ i, x ∈ V i := by
  classical
  have hiA : ∀ i : ιᵒᵖ, IsAffine ((descendingOpensDiagram V hanti).obj i) :=
    fun i ↦ haff i.unop
  have hcpt : ∀ i : ιᵒᵖ, CompactSpace ((descendingOpensDiagram V hanti).obj i) := fun i ↦
    have := hiA i; inferInstance
  have hnei : ∀ i : ιᵒᵖ, Nonempty ((descendingOpensDiagram V hanti).obj i) := fun i ↦
    (hne i.unop).to_subtype
  have hah : ∀ {i j : ιᵒᵖ} (f : i ⟶ j),
      IsAffineHom ((descendingOpensDiagram V hanti).map f) := fun {i j} f ↦ by
    have h₁ : IsAffine ((V i.unop : Scheme.{u})) := haff i.unop
    have h₂ : IsAffine ((V j.unop : Scheme.{u})) := haff j.unop
    exact inferInstanceAs (IsAffineHom (U.homOfLE (hanti (leOfHom f.unop))))
  set c := (affineLimitCone (descendingOpensDiagram V hanti)).cone with hc
  obtain ⟨z⟩ := Scheme.nonempty_of_isLimit (descendingOpensDiagram V hanti) c
    (affineLimitCone (descendingOpensDiagram V hanti)).isLimit
  have hconst : ∀ {i j : ιᵒᵖ} (_ : i ⟶ j),
      c.π.app i ≫ descendingOpensDiagramι V hanti i
        = c.π.app j ≫ descendingOpensDiagramι V hanti j := by
    intro i j f
    rw [← c.w f, Category.assoc, descendingOpensDiagram_map_ι]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨(c.π.app (Opposite.op i₀) ≫ descendingOpensDiagramι V hanti (Opposite.op i₀)).base z,
    fun i ↦ ?_⟩
  obtain ⟨j, hj₀, hji⟩ := directed_of (· ≤ ·) i₀ i
  have e := congrArg (fun f ↦ f.base z)
    ((hconst (j := Opposite.op i₀) (Opposite.op (homOfLE hj₀))).symm.trans
      (hconst (j := Opposite.op i) (Opposite.op (homOfLE hji))))
  change _ ∈ (V i : Set U)
  rw [e, ← range_descendingOpensDiagramι V hanti i]
  exact ⟨(c.π.app (Opposite.op i)).base z, rfl⟩

/-- A descending sequence of nonempty affine opens of a scheme has a point of the scheme in every
member. -/
theorem exists_mem_iInter_of_antitone_isAffineOpen (V : ℕ → U.Opens) (hanti : Antitone V)
    (haff : ∀ n, IsAffineOpen (V n)) (hne : ∀ n, (V n : Set U).Nonempty) :
    ∃ x : U, ∀ n, x ∈ V n := by
  obtain ⟨x, hx⟩ := exists_mem_of_directed_isAffineOpen (ι := ULift.{u} ℕ)
    (fun i ↦ V i.down) (fun _ _ h ↦ hanti h) (fun i ↦ haff i.down) fun i ↦ hne i.down
  exact ⟨x, fun n ↦ hx ⟨n⟩⟩

end AlgebraicGeometry.Scheme
