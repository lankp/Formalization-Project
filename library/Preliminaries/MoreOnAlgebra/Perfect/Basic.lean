/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Perfect/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Algebra.Shrink
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.Embedding.StupidTrunc
public import Mathlib.Algebra.Homology.HomotopyCategory.Plus
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import Mathlib.Data.Int.Interval
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.Flat.Basic
public import Preliminaries.DerivedCategories.OperationsOnFullSubcategories
public import Preliminaries.MoreOnAlgebra.Perfect.Defs
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Characterization
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FlatRepresentative
import Preliminaries.Tags.EgaSgaAttribute

@[expose] public section

/-!
# Permanence properties of perfect objects of the derived category of a ring

Let `R` be a ring and let `D(R)` be the derived category of `R`-modules. This module records the
permanence properties of the perfect objects of `D(R)`, in the sense of
`DCAG.Perfect.IsPerfect`: perfectness is invariant under isomorphism and shift, it is a
two-out-of-three property along a distinguished triangle, a bounded complex of perfect modules
represents a perfect object, and a bounded object all of whose cohomology modules are perfect is
itself perfect.

## Main definitions

* `DCAG.Perfect.HasFlatRepresentative`: finite Tor dimension in a prescribed interval,
  expressed by the existence of a bounded complex of flat modules representing the object.

## Main results

* `DCAG.Perfect.isPerfect_of_distinguished` ([stacks 066R]): if two of the three objects of
  a distinguished triangle in `D(R)` are perfect, so is the third.
* `DCAG.Perfect.isPerfect_of_bounded_of_cohomology_isPerfect` ([stacks 066U]): a bounded
  object of `D(R)` whose cohomology modules are all perfect is perfect.
* `DCAG.Perfect.isPerfect_iff_pseudoCoherent_and_finiteTorDimension` ([stacks 0658]): an
  object of `D(R)` is perfect exactly when it is pseudo-coherent and of finite Tor dimension, and a
  pseudo-coherent object of Tor amplitude in `[a, b]` has a finite-projective representative
  concentrated in those degrees.
* `DCAG.Perfect.cokernel_flat_of_hasFlatRepresentative`: a bounded above complex of flat
  modules with a flat representative supported in `[a, b]` has flat cokernel in degree `a`.

## Implementation notes

Finite Tor dimension is recorded by `HasFlatRepresentative`, the existence of a bounded flat
representative; by [stacks 0654] this is precisely Tor amplitude in the given interval, and unlike
the derived-tensor formulation it makes sense when the carrier universe of the modules is
independent of the universe of the ring.

A quasi-isomorphism is always represented by an isomorphism in the derived category, and since
`Iso` is data rather than a proposition the existential statements record `Nonempty` of it. The
two-out-of-three statement, whose source asserts three conclusions at once, is expressed as the
conjunction of its three directional implications.

For the summands of a perfect biproduct the two conclusions of the source are expressed as a
conjunction. When the carrier universe of the modules is independent of the universe of the ring,
the terms of a bounded finite-projective representative are supported on a quotient of the ring by
the annihilator of a single finite projective module, and that quotient is small enough to live in
the carrier universe; extension and restriction of coefficients along it reduce the statement to
the case where finite free complements fit in the carrier universe.

Both inductions on a cohomological window proceed by splitting off the top degree: for a complex
this is the stupid truncation triangle relating the complex, its top term placed in that degree,
and the truncation below it; for an object of `D(R)` it is the truncation triangle of the
canonical t-structure.

## References

* [Stacks Project, Tag 0658](https://stacks.math.columbia.edu/tag/0658)
* [Stacks Project, Tag 066R](https://stacks.math.columbia.edu/tag/066R)
* [Stacks Project, Tag 066S](https://stacks.math.columbia.edu/tag/066S)
* [Stacks Project, Tag 066T](https://stacks.math.columbia.edu/tag/066T)
* [Stacks Project, Tag 066U](https://stacks.math.columbia.edu/tag/066U)
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u v

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.Perfect

/-- A flat representative supported in `[a, b]`. By [stacks 0654] this is precisely Tor
amplitude in `[a, b]`; this form also applies when the module carrier has a universe
independent of the universe of the ring. -/
def HasFlatRepresentative {R : Type u} [CommRing R]
    (K : DerivedCategory (ModuleCat.{max u v} R)) (a b : ℤ) : Prop :=
  ∃ E : CochainComplex (ModuleCat.{max u v} R) ℤ,
    (∀ i : ℤ, Module.Flat R (E.X i)) ∧ E.IsStrictlyGE a ∧ E.IsStrictlyLE b ∧
      Nonempty (K ≅ DerivedCategory.Q.obj E)

/-! ### Invariance of perfectness under isomorphism and shift -/

/-- Perfectness is invariant under isomorphism in the derived category. -/
private lemma isPerfect_of_iso {R : Type u} [Ring R] [HasDerivedCategory (ModuleCat.{v} R)]
    {X Y : DerivedCategory (ModuleCat.{v} R)} (e : X ≅ Y) (h : IsPerfect Y) :
    IsPerfect X := by
  obtain ⟨P, a, b, ha, hb, hf, hp, ⟨e'⟩⟩ := h
  exact ⟨P, a, b, ha, hb, hf, hp, ⟨e ≪≫ e'⟩⟩

/-- Perfectness is invariant under shift: shift a bounded finite projective representative. -/
private lemma isPerfect_shift {R : Type u} [Ring R] [HasDerivedCategory (ModuleCat.{v} R)]
    (X : DerivedCategory (ModuleCat.{v} R)) (n : ℤ) (h : IsPerfect X) :
    IsPerfect (X⟦n⟧) := by
  obtain ⟨P, a, b, ha, hb, hf, hp, ⟨e⟩⟩ := h
  let P' := (shiftFunctor (CochainComplex (ModuleCat.{v} R) ℤ) n).obj P
  refine ⟨P', a - n, b - n, ?_, ?_, ?_, ?_, ?_⟩
  · exact P.isStrictlyGE_shift a n (a - n) (by omega)
  · exact P.isStrictlyLE_shift b n (b - n) (by omega)
  · intro i
    dsimp [P']
    exact hf _
  · intro i
    dsimp [P']
    exact hp _
  · exact ⟨(shiftFunctor (DerivedCategory (ModuleCat.{v} R)) n).mapIso e ≪≫
      (DerivedCategory.Q.commShiftIso n).symm.app P⟩

/-! ### Perfect complexes in distinguished triangles -/

/-- The mapping cone of a map of bounded complexes of finite projective modules is again a bounded
complex of finite projective modules, hence perfect. -/
private lemma cone_perfect {R : Type u} [Ring R] [HasDerivedCategory (ModuleCat.{v} R)]
    {P₁ P₂ : CochainComplex (ModuleCat.{v} R) ℤ} (f : P₁ ⟶ P₂)
    (a₁ b₁ a₂ b₂ : ℤ)
    (hge₁ : P₁.IsStrictlyGE a₁) (hle₁ : P₁.IsStrictlyLE b₁)
    (hge₂ : P₂.IsStrictlyGE a₂) (hle₂ : P₂.IsStrictlyLE b₂)
    (hf₁ : ∀ i, Module.Finite R (P₁.X i))
    (hp₁ : ∀ i, Module.Projective R (P₁.X i))
    (hf₂ : ∀ i, Module.Finite R (P₂.X i))
    (hp₂ : ∀ i, Module.Projective R (P₂.X i)) :
    IsPerfect (DerivedCategory.Q.obj (CochainComplex.mappingCone f)) := by
  let _ := hge₁
  let _ := hle₁
  let _ := hge₂
  let _ := hle₂
  let _ (i : ℤ) := hp₁ i
  let _ (i : ℤ) := hp₂ i
  refine ⟨_, min (a₁ - 1) a₂, max (b₁ - 1) b₂,
    CochainComplex.isStrictlyGE_mappingCone f a₁ a₂ _, ?_, ?_, ?_, ⟨Iso.refl _⟩⟩
  · rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    rw [CochainComplex.mappingCone.isZero_X_iff]
    exact ⟨P₁.isZero_of_isStrictlyLE b₁ _ (by omega),
      P₂.isZero_of_isStrictlyLE b₂ _ (by omega)⟩
  · intro i
    let _ := hf₁ (i + 1)
    let _ := hf₂ i
    change Module.Finite R
      (HomologicalComplex.homotopyCofiber.X (C := ModuleCat.{v} R) f i)
    rw [Module.Finite.equiv_iff
      (HomologicalComplex.homotopyCofiber.XIsoBiprod f i (i + 1) (by simp)).toLinearEquiv]
    rw [Module.Finite.equiv_iff (ModuleCat.biprodIsoProd _ _).toLinearEquiv]
    infer_instance
  · intro i
    let _ : Module.Projective R (↑(P₁.X (i + 1)) × ↑(P₂.X i)) := inferInstance
    let _ : Module.Projective R ↑(P₁.X (i + 1) ⊞ P₂.X i) :=
      Module.Projective.of_equiv (ModuleCat.biprodIsoProd _ _).symm.toLinearEquiv
    change Module.Projective R
      (HomologicalComplex.homotopyCofiber.X (C := ModuleCat.{v} R) f i)
    exact Module.Projective.of_equiv
      (HomologicalComplex.homotopyCofiber.XIsoBiprod f i (i + 1) (by simp)).symm.toLinearEquiv

/-- If the first two objects of a distinguished triangle are perfect, so is the third: realize the
first morphism by a map of bounded complexes of finite projective modules, using that the chosen
representative of the first object is K-projective, and identify the third object with the mapping
cone of that map. -/
private lemma perfect_obj₃ {R : Type u} [Ring R] [HasDerivedCategory (ModuleCat.{v} R)]
    (T : Triangle (DerivedCategory (ModuleCat.{v} R)))
    (hT : T ∈ distinguishedTriangles)
    (h₁ : IsPerfect T.obj₁) (h₂ : IsPerfect T.obj₂) :
    IsPerfect T.obj₃ := by
  obtain ⟨P₁, a₁, b₁, hge₁, hle₁, hf₁, hp₁, ⟨e₁⟩⟩ := h₁
  obtain ⟨P₂, a₂, b₂, hge₂, hle₂, hf₂, hp₂, ⟨e₂⟩⟩ := h₂
  let _ := hle₁
  let _ (i : ℤ) := hp₁ i
  let _ : P₁.IsKProjective := CochainComplex.isKProjective_of_projective P₁ b₁
  let q := HomotopyCategory.quotient (ModuleCat.{v} R) (ComplexShape.up ℤ)
  let qiso := DerivedCategory.quotientCompQhIso (ModuleCat.{v} R)
  let g : DerivedCategory.Qh.obj (q.obj P₁) ⟶ DerivedCategory.Qh.obj (q.obj P₂) :=
    qiso.hom.app P₁ ≫ e₁.inv ≫ T.mor₁ ≫ e₂.hom ≫ qiso.inv.app P₂
  obtain ⟨g', hg'⟩ := (CochainComplex.IsKProjective.Qh_map_bijective P₁ (q.obj P₂)).2 g
  obtain ⟨f, rfl⟩ := q.map_surjective g'
  have hf : DerivedCategory.Q.map f = e₁.inv ≫ T.mor₁ ≫ e₂.hom := by
    apply (cancel_epi (qiso.hom.app P₁)).1
    rw [← qiso.hom.naturality f]
    change DerivedCategory.Qh.map (q.map f) ≫ qiso.hom.app P₂ = _
    rw [hg']
    simp [g, Category.assoc]
  obtain ⟨C, a, b, hge, hle, hfin, hproj, ⟨ec⟩⟩ :=
    cone_perfect f a₁ b₁ a₂ b₂ hge₁ hle₁ hge₂ hle₂ hf₁ hp₁ hf₂ hp₂
  exact ⟨C, a, b, hge, hle, hfin, hproj, ⟨
    (Triangle.π₃.mapIso (isoTriangleOfIso₁₂ T
      (DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle f)) hT
      (DerivedCategory.mappingCone_triangle_distinguished f) e₁ e₂ (by
          change T.mor₁ ≫ e₂.hom = e₁.hom ≫ DerivedCategory.Q.map f
          rw [hf]
          simp))).trans ec⟩⟩

/-- **Stacks 066R.** In a distinguished triangle in `D(R)`, if two of the three objects are
perfect, then so is the third. -/
@[stacks 066R]
theorem isPerfect_of_distinguished
    {R : Type u} [Ring R] [HasDerivedCategory (ModuleCat.{v} R)]
    (T : Triangle (DerivedCategory (ModuleCat.{v} R)))
    (hT : T ∈ distinguishedTriangles) :
    (IsPerfect T.obj₁ → IsPerfect T.obj₂ → IsPerfect T.obj₃) ∧
    (IsPerfect T.obj₁ → IsPerfect T.obj₃ → IsPerfect T.obj₂) ∧
    (IsPerfect T.obj₂ → IsPerfect T.obj₃ → IsPerfect T.obj₁) := by
  refine ⟨perfect_obj₃ T hT, fun h₁ h₃ => ?_, fun h₂ h₃ => ?_⟩
  · exact perfect_obj₃ T.invRotate (inv_rot_of_distTriang T hT)
      (isPerfect_shift T.obj₃ (-1) h₃) h₁
  · exact isPerfect_of_iso (shiftShiftNeg T.obj₁ 1).symm (isPerfect_shift (T.obj₁⟦(1 : ℤ)⟧) (-1)
      (perfect_obj₃ T.rotate (rot_of_distTriang T hT) h₂ h₃))

/-! ### Perfectness from perfect cohomology -/

/-- An object concentrated in a single degree with perfect cohomology there is perfect. -/
private lemma perfect_of_single_cohomology {R : Type u} [Ring R]
    (X : DerivedCategory (ModuleCat.{v} R)) (n : ℤ) [X.IsGE n] [X.IsLE n]
    (h : IsPerfectModule (R := R)
      ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) n).obj X)) :
    IsPerfect X := by
  obtain ⟨Y, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE X n
  let eH : (DerivedCategory.homologyFunctor (ModuleCat.{v} R) n).obj X ≅ Y :=
    (DerivedCategory.homologyFunctor (ModuleCat.{v} R) n).mapIso e ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{v} R) n).app Y
  exact isPerfect_of_iso
    (e ≪≫ (DerivedCategory.singleFunctor (ModuleCat.{v} R) n).mapIso eH.symm ≪≫
      ((DerivedCategory.singleFunctors (ModuleCat.{v} R)).shiftIso (-n) n 0 (by simp)).symm.app _)
    (isPerfect_shift _ (-n) h)

/-- If the third object of a distinguished triangle has vanishing cohomology in degrees `i` and
`i - 1`, then the first morphism is an isomorphism on cohomology in degree `i`. -/
private lemma isIso_homology_mor₁ {R : Type u} [Ring R]
    (T : Triangle (DerivedCategory (ModuleCat.{v} R))) (hT : T ∈ distinguishedTriangles)
    (i : ℤ)
    (h₀ : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).obj T.obj₃))
    (h₁ : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) (i - 1)).obj T.obj₃)) :
    IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).map T.mor₁) := by
  have : Epi ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).map T.mor₁) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff T hT i).2 (h₀.eq_of_tgt _ _)
  have : Mono ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).map T.mor₁) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T hT (i - 1) i (by omega)).2
      (h₁.eq_of_src _ _)
  exact isIso_of_mono_of_epi _

/-- If the first object of a distinguished triangle has vanishing cohomology in degrees `i` and
`i + 1`, then the second morphism is an isomorphism on cohomology in degree `i`. -/
private lemma isIso_homology_mor₂ {R : Type u} [Ring R]
    (T : Triangle (DerivedCategory (ModuleCat.{v} R))) (hT : T ∈ distinguishedTriangles)
    (i : ℤ)
    (h₀ : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).obj T.obj₁))
    (h₁ : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) (i + 1)).obj T.obj₁)) :
    IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).map T.mor₂) := by
  have : Mono ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).map T.mor₂) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff T hT i).2 (h₀.eq_of_src _ _)
  have : Epi ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).map T.mor₂) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff T hT i (i + 1) (by omega)).2
      (h₁.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- Induction on the width of the supporting window for the canonical t-structure: an object with
cohomology concentrated in `[a, a + n]` and perfect there is perfect, by cutting it with the
truncation triangle at the top of the window. -/
private lemma perfect_interval {R : Type u} [CommRing R] (a : ℤ) (n : ℕ)
    (K : DerivedCategory (ModuleCat.{v} R)) [K.IsGE a] [K.IsLE (a + n)]
    (hH : ∀ i : ℤ, a ≤ i → i ≤ a + n →
      IsPerfectModule (R := R)
        ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).obj K)) :
    IsPerfect K := by
  induction n generalizing K with
  | zero =>
      have : K.IsLE a := DerivedCategory.TStructure.t.isLE_of_le K (a + (0 : ℕ)) a (by omega)
      exact perfect_of_single_cohomology K a (hH a le_rfl (by omega))
  | succ n ih =>
      let b : ℤ := a + (n + 1 : ℕ)
      let T := (DerivedCategory.TStructure.t.triangleLTGE b).obj K
      have hT : T ∈ distinguishedTriangles :=
        DerivedCategory.TStructure.t.triangleLTGE_distinguished b K
      have : K.IsLE b := by
        dsimp [b]
        assumption
      have : T.obj₁.IsGE a := by
        change DerivedCategory.TStructure.t.IsGE
          ((DerivedCategory.TStructure.t.truncLT b).obj K) a
        infer_instance
      have : T.obj₁.IsLE (a + n) := by
        change DerivedCategory.TStructure.t.IsLE
          ((DerivedCategory.TStructure.t.truncLT b).obj K) (a + n)
        exact DerivedCategory.TStructure.t.isLE_truncLT_obj K b (a + n) (by dsimp [b]; omega)
      have : T.obj₃.IsLE b := by
        change DerivedCategory.TStructure.t.IsLE
          ((DerivedCategory.TStructure.t.truncGE b).obj K) b
        infer_instance
      have hleft : IsPerfect T.obj₁ := by
        apply ih T.obj₁
        intro i hai hia
        have hzi : IsZero
            ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).obj T.obj₃) :=
          DerivedCategory.isZero_of_isGE T.obj₃ b i (by omega)
        have hzim : IsZero
            ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) (i - 1)).obj T.obj₃) :=
          DerivedCategory.isZero_of_isGE T.obj₃ b (i - 1) (by omega)
        have := isIso_homology_mor₁ T hT i hzi hzim
        exact isPerfect_of_iso ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).mapIso
          (asIso ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).map T.mor₁)))
          (hH i hai (by omega))
      have hright : IsPerfect T.obj₃ := by
        have hz : IsZero
            ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) b).obj T.obj₁) :=
          DerivedCategory.isZero_of_isLE T.obj₁ (b - 1) b (by omega)
        have hz' : IsZero
            ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) (b + 1)).obj T.obj₁) :=
          DerivedCategory.isZero_of_isLE T.obj₁ (b - 1) (b + 1) (by omega)
        have := isIso_homology_mor₂ T hT b hz hz'
        apply perfect_of_single_cohomology T.obj₃ b
        exact isPerfect_of_iso ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).mapIso
          (asIso ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) b).map T.mor₂)).symm)
          (hH b (by omega) (by omega))
      exact (isPerfect_of_distinguished T hT).2.1 hleft hright

/-- **Stacks 066U.** A bounded object of the derived category of modules whose cohomology modules
are all perfect is itself perfect. -/
@[stacks 066U, sga "6 I 4.15" "special case"]
theorem isPerfect_of_bounded_of_cohomology_isPerfect
    {R : Type u} [CommRing R] (K : DerivedCategory (ModuleCat.{v} R))
    (hK : (∃ a : ℤ, K.IsGE a) ∧ ∃ b : ℤ, K.IsLE b)
    (hH : ∀ i : ℤ,
      IsPerfectModule (R := R)
        ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).obj K)) :
    IsPerfect K := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hK
  by_cases hab : a ≤ b
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = a + n := ⟨(b - a).toNat, by omega⟩
    exact perfect_interval a n K (fun i _ _ => hH i)
  · have : K.IsLE a := DerivedCategory.TStructure.t.isLE_of_le K b a (by omega)
    exact perfect_of_single_cohomology K a (hH a)

/-! ### Perfectness of the summands of a biproduct -/

section BiproductSummands

open scoped TensorProduct
open CategoryTheory.ShortComplex.ShortExact

-- Recognizing the coefficient-extension functor as exact, and its unit as an isomorphism, reads
-- instances through carrier-level identifications of tensor products; this needs the pre-4.x
-- defeq transparency behaviour.
set_option backward.isDefEq.respectTransparency false

/-- A complex supported in `[a, b]` has vanishing terms outside that window. -/
private lemma isZero_X_of_lt_or_lt {R : Type u} [Ring R]
    (P : CochainComplex (ModuleCat.{v} R) ℤ) (a b i : ℤ) [P.IsStrictlyGE a] [P.IsStrictlyLE b]
    (hi : i < a ∨ b < i) : IsZero (P.X i) := by
  rcases hi with hi | hi
  · exact P.isZero_of_isStrictlyGE a i hi
  · exact P.isZero_of_isStrictlyLE b i hi

/-- A complex with a vanishing term in degree `n` has vanishing cohomology there. -/
private lemma isZero_homology_Q_obj {R : Type u} [Ring R]
    (P : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ) (h : IsZero (P.X n)) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) n).obj
      (DerivedCategory.Q.obj P)) :=
  (ShortComplex.isZero_homology_of_isZero_X₂ (P.sc n) h).of_iso
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{v} R) n).app P)

/-- The canonical truncation of a complex vanishing strictly above `b` again vanishes strictly
above `b`, since the truncation map is an epimorphism in every degree. -/
private lemma truncGE_isStrictlyLE_aux {R : Type u} [Ring R]
    (P : CochainComplex (ModuleCat.{v} R) ℤ) (a b : ℤ) (hP : P.IsStrictlyLE b) :
    (P.truncGE a).IsStrictlyLE b := by
  rw [CochainComplex.isStrictlyLE_iff] at hP ⊢
  intro i hi
  have : Epi ((P.πTruncGE a).f i) := by
    unfold CochainComplex.πTruncGE
    infer_instance
  exact IsZero.of_epi ((P.πTruncGE a).f i) (hP i hi)

/-- The canonical truncation `Q≥a` of a complex of finite projective modules whose cokernel in
degree `a` is flat again has finite projective terms. -/
private lemma finite_projective_truncGE_X {R : Type u} [CommRing R]
    (Q : CochainComplex (ModuleCat.{v} R) ℤ) (a : ℤ)
    (hfin : ∀ n, Module.Finite R (Q.X n)) (hproj : ∀ n, Module.Projective R (Q.X n))
    (hC : Module.Flat R (cokernel (Q.d (a - 1) a) : ModuleCat.{v} R)) (n : ℤ) :
    Module.Finite R ((Q.truncGE a).X n) ∧ Module.Projective R ((Q.truncGE a).X n) := by
  rcases lt_trichotomy n a with hn | hn | hn
  · have := ModuleCat.isZero_iff_subsingleton.mp ((Q.truncGE a).isZero_of_isStrictlyGE a n hn)
    exact ⟨inferInstance, inferInstance⟩
  · subst n
    let e : (Q.truncGE a).X a ≅ cokernel (Q.d (a - 1) a) := Q.truncGEXIsoOpcycles a ≪≫
      IsColimit.coconePointUniqueUpToIso (Q.opcyclesIsCokernel (a - 1) a (by simp))
        (colimit.isColimit _)
    let _ := hfin (a - 1)
    let _ := hfin a
    let _ := hproj a
    let _ : Module.FinitePresentation R (Q.X a) :=
      Module.finitePresentation_of_projective R (Q.X a)
    have hfpQ : Module.FinitePresentation R
        (Q.X a ⧸ LinearMap.range (Q.d (a - 1) a).hom) :=
      Module.finitePresentation_of_surjective
        (LinearMap.range (Q.d (a - 1) a).hom).mkQ
        (Submodule.mkQ_surjective _)
        (by rw [Submodule.ker_mkQ]; exact Submodule.fg_range _)
    have hfpC : Module.FinitePresentation R
        (cokernel (Q.d (a - 1) a) : ModuleCat.{v} R) :=
      Module.FinitePresentation.of_equiv
        (ModuleCat.cokernelIsoRangeQuotient (Q.d (a - 1) a)).toLinearEquiv.symm
    have hfp : Module.FinitePresentation R ((Q.truncGE a).X a) :=
      Module.FinitePresentation.of_equiv e.toLinearEquiv.symm
    have hf : Module.Flat R ((Q.truncGE a).X a) := Module.Flat.of_linearEquiv e.toLinearEquiv
    exact ⟨inferInstance, Module.Flat.projective_of_finitePresentation⟩
  · let e : (Q.truncGE a).X n ≅ Q.X n := Q.truncGEXIso a n hn
    exact ⟨Module.Finite.equiv e.toLinearEquiv.symm,
      Module.Projective.of_equiv e.toLinearEquiv.symm⟩

end BiproductSummands

/-! ### Perfectness as pseudo-coherence together with finite Tor dimension -/

section PseudoCoherenceAndTorDimension

/-- **Flatness of the cokernel at the bottom of the window.** Let `P` be a bounded above complex
of flat `R`-modules whose image in `D(R)` admits a flat representative supported in `[a, b]`. Then
the cokernel of the differential `P^{a-1} → P^a` is a flat `R`-module. This is [stacks 0653] for
`P`, read through the flat-representative formulation of Tor amplitude, and it holds with the
carrier universe of the modules independent of the universe of the ring. -/
theorem cokernel_flat_of_hasFlatRepresentative
    {R : Type u} [CommRing R] (P : CochainComplex (ModuleCat.{max u v} R) ℤ)
    (a b : ℤ) (hbounded : TorAmplitude.BoundedAbove P)
    (hflat : TorAmplitude.IsComplexOfFlats P)
    (hamp : HasFlatRepresentative (DerivedCategory.Q.obj P) a b) :
    Module.Flat R (cokernel (P.d (a - 1) a) : ModuleCat.{max u v} R) := by
  obtain ⟨E, hEflat, hGE, hLE, ⟨e⟩⟩ := hamp
  have : Small.{max u v} R := small_max R
  exact TorAmplitude.cokernel_flat_of_flat_representative P E a b
    hbounded hflat hEflat hGE hLE e

/-- An object with a flat representative supported in `[a, b]` has vanishing cohomology outside
`[a, b]`: the representative itself has vanishing terms in those degrees. -/
lemma homology_isZero_of_hasFlatRepresentative
    {R : Type u} [CommRing R] (K : DerivedCategory (ModuleCat.{max u v} R))
    (a b i : ℤ) (hK : HasFlatRepresentative K a b) (hi : i < a ∨ b < i) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} R) i).obj K) := by
  obtain ⟨E, -, hGE, hLE, ⟨e⟩⟩ := hK
  exact (isZero_homology_Q_obj E i (isZero_X_of_lt_or_lt E a b i hi)).of_iso
    ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} R) i).mapIso e)

/-- The canonical truncation of a complex vanishing strictly above `b` again vanishes strictly
above `b`, since the truncation map is an epimorphism in every degree. -/
lemma truncGE_isStrictlyLE
    {R : Type u} [CommRing R] (P : CochainComplex (ModuleCat.{max u v} R) ℤ)
    (a b : ℤ) (hP : P.IsStrictlyLE b) : (P.truncGE a).IsStrictlyLE b :=
  truncGE_isStrictlyLE_aux P a b hP

/-- **The finite-projective representative in a prescribed Tor window.** A pseudo-coherent object
with a flat representative supported in `[a, b]` is represented by a complex of finite projective
modules concentrated in `[a, b]`. Pseudo-coherence supplies a finite free representative `F`
vanishing strictly above `b`; the flat representative makes the cokernel of `F^{a-1} → F^a` flat,
and it is finitely presented, hence finite projective, so the canonical truncation `F≥a` has the
required terms. -/
private theorem finiteProjectiveRepresentative
    {R : Type u} [CommRing R] (K : DerivedCategory (ModuleCat.{max u v} R))
    (a b : ℤ) (hpseudo : DCAG.PseudoCoherence.IsPseudoCoherent K)
    (hamp : HasFlatRepresentative K a b) :
    ∃ E : CochainComplex (ModuleCat.{max u v} R) ℤ,
      (∀ i : ℤ, Module.Finite R (E.X i) ∧ Module.Projective R (E.X i)) ∧
        E.IsStrictlyGE a ∧ E.IsStrictlyLE b ∧ Nonempty (K ≅ DerivedCategory.Q.obj E) := by
  obtain ⟨F, α, hFfree, hFLE, hα⟩ :=
    (DCAG.PseudoCoherence.pseudoCoherent_iff_pseudoCoherentFrom_all_iff_finiteProjective
      K b).2.2 hpseudo fun i hi =>
        homology_isZero_of_hasFlatRepresentative K a b i hamp (Or.inr hi)
  have hFflat : TorAmplitude.IsComplexOfFlats F := fun i => by
    let : Module.Free R (F.X i) := hFfree i |>.2
    infer_instance
  obtain ⟨A, hAflat, hAGE, hALE, ⟨eA⟩⟩ := hamp
  have hEaflat : Module.Flat R (cokernel (F.d (a - 1) a) : ModuleCat.{max u v} R) :=
    cokernel_flat_of_hasFlatRepresentative F a b
      ⟨b, (CochainComplex.isStrictlyLE_iff F b).mp hFLE⟩ hFflat
      ⟨A, hAflat, hAGE, hALE, ⟨(asIso α) ≪≫ eA⟩⟩
  have hFGE : F.IsGE a := by
    rw [CochainComplex.isGE_iff]
    intro i hi
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact (homology_isZero_of_hasFlatRepresentative K a b i
      ⟨A, hAflat, hAGE, hALE, ⟨eA⟩⟩ (Or.inl hi)).of_iso
      (((DerivedCategory.homologyFunctorFactors (ModuleCat.{max u v} R) i).app F).symm ≪≫
        (DerivedCategory.homologyFunctor (ModuleCat.{max u v} R) i).mapIso (asIso α))
  exact ⟨F.truncGE a, finite_projective_truncGE_X F a (fun i => (hFfree i).1)
    (fun i => have := (hFfree i).2; inferInstance) hEaflat, inferInstance,
    truncGE_isStrictlyLE F a b hFLE,
    ⟨(asIso α).symm ≪≫ asIso (DerivedCategory.Q.map (F.πTruncGE a))⟩⟩

/-- **Stacks 0658.** An object of `D(R)` is perfect if and only if it is pseudo-coherent and has
finite Tor dimension, the latter being recorded by the existence of a bounded flat representative.
Moreover a pseudo-coherent object whose Tor amplitude lies in `[a, b]` is represented by a complex
of finite projective modules concentrated in the degrees `[a, b]`. -/
@[stacks 0658,
  sga "5 VIII 8.1" "commutative rings only",
  sga "6 I 5.8.1" "module over a ring",
  sga "6 I 5.8" "special case"]
theorem isPerfect_iff_pseudoCoherent_and_finiteTorDimension
    {R : Type u} [CommRing R] (K : DerivedCategory (ModuleCat.{max u v} R)) :
    (IsPerfect K ↔
      DCAG.PseudoCoherence.IsPseudoCoherent K ∧
        ∃ a b : ℤ, HasFlatRepresentative K a b) ∧
      ∀ a b : ℤ, DCAG.PseudoCoherence.IsPseudoCoherent K →
        HasFlatRepresentative K a b →
        ∃ E : CochainComplex (ModuleCat.{max u v} R) ℤ,
          (∀ i : ℤ, Module.Finite R (E.X i) ∧ Module.Projective R (E.X i)) ∧
            E.IsStrictlyGE a ∧ E.IsStrictlyLE b ∧
              Nonempty (K ≅ DerivedCategory.Q.obj E) := by
  refine ⟨⟨fun ⟨P, a, b, hGE, hLE, hfinite, hprojective, e⟩ => ?_,
    fun ⟨hpseudo, a, b, hamp⟩ => ?_⟩, finiteProjectiveRepresentative K⟩
  · refine ⟨?_, a, b, P, fun i => ?_, hGE, hLE, e⟩
    · exact
        (DCAG.PseudoCoherence.pseudoCoherent_iff_pseudoCoherentFrom_all_iff_finiteProjective
          K b).2.1.mpr ⟨P, ⟨b, hLE⟩, fun i => ⟨hfinite i, hprojective i⟩, e.map Iso.symm⟩
    · have := hprojective i
      infer_instance
  · obtain ⟨E, hfp, hGE, hLE, e⟩ := finiteProjectiveRepresentative K a b hpseudo hamp
    exact ⟨E, a, b, hGE, hLE, fun i => (hfp i).1, fun i => (hfp i).2, e⟩

end PseudoCoherenceAndTorDimension

end DCAG.Perfect
