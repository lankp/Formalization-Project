/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/SpreadingOut/Smooth.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Limits.Filtered
public import Mathlib.CategoryTheory.Limits.Presentation
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.RingTheory.Smooth.NoetherianDescent
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Std.Tactic.BVDecide.Normalize.Prop
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Smooth ring maps over a filtered colimit of rings

## Main results

* `RingHom.Smooth.exists_baseChange_smooth_of_colimitPresentation`: let `A = colim A_i` be a
  filtered colimit of `R`-algebras and `B → C` a map of `R`-algebras of finite presentation. If
  `A ⊗[R] B → A ⊗[R] C` is smooth, then so is `A_i ⊗[R] B → A_i ⊗[R] C` for some `i`.

## References

* [Stacks Project, Tag 0C0B](https://stacks.math.columbia.edu/tag/0C0B)
* [Stacks Project, Tag 0CAQ](https://stacks.math.columbia.edu/tag/0CAQ)
-/

@[expose] public section

universe u v w t

namespace DCAG.SpreadingOut.Smoothness

open CategoryTheory Limits TensorProduct

variable {R : Type u} [CommRing R]

/-- Along a cocone of rings under the diagram of rings underlying a diagram of `R`-algebras over a
filtered index category, the composite `R → Aⱼ → s.pt` is independent of `j`. -/
public lemma app_algebraMap_eq {J : Type w} [Category.{t} J] [IsFiltered J]
    {F : J ⥤ CommAlgCat.{v} R}
    (s : Cocone (F ⋙ forget₂ (CommAlgCat.{v} R) CommRingCat.{v})) (j k : J) (r : R) :
    (s.ι.app j).hom (algebraMap R (F.obj j) r) = (s.ι.app k).hom (algebraMap R (F.obj k) r) := by
  have h : ∀ (i : J) (l : i ⟶ IsFiltered.max j k) (x : F.obj i), (s.ι.app i).hom x =
      (s.ι.app (IsFiltered.max j k)).hom ((F.map l).hom x) := by
    intro i l x
    conv_lhs => rw [← s.w l]
    simp
  rw [h j (IsFiltered.leftToMax j k), h k (IsFiltered.rightToMax j k)]
  simp

/-- The forgetful functor to rings carries a colimit presentation of an `R`-algebra over a
filtered index category to a colimit presentation of the underlying ring. -/
public noncomputable def isColimitForget₂ {J : Type w} [Category.{t} J] [IsFiltered J]
    {A : CommAlgCat.{v} R} (pres : ColimitPresentation J A) :
    IsColimit ((forget₂ (CommAlgCat.{v} R) CommRingCat.{v}).mapCocone pres.cocone) := by
  classical
  have key : ∀ s : Cocone (pres.diag ⋙ forget₂ (CommAlgCat.{v} R) CommRingCat.{v}),
      ∃! l : ((forget₂ (CommAlgCat.{v} R) CommRingCat.{v}).mapCocone pres.cocone).pt ⟶ s.pt,
        ∀ j, ((forget₂ (CommAlgCat.{v} R) CommRingCat.{v}).mapCocone pres.cocone).ι.app j ≫ l =
          s.ι.app j := by
    intro s
    have hw : ∀ {j k : J} (f : j ⟶ k) (x : ↥(pres.diag.obj j)),
        (s.ι.app k).hom ((pres.diag.map f).hom x) = (s.ι.app j).hom x := by
      intro j k f x
      conv_rhs => rw [← s.w f]
      simp
    obtain ⟨j₀⟩ : Nonempty J := IsFiltered.nonempty
    let _algs : Algebra R ↥s.pt :=
      ((s.ι.app j₀).hom.comp (algebraMap R ↥(pres.diag.obj j₀))).toAlgebra
    have hmap : ∀ (j : J) (r : R),
        (s.ι.app j).hom (algebraMap R ↥(pres.diag.obj j) r) = algebraMap R ↥s.pt r := fun j r => by
      simpa [RingHom.algebraMap_toAlgebra] using app_algebraMap_eq s j j₀ r
    let t : Cocone pres.diag :=
      { pt := CommAlgCat.of R ↥s.pt
        ι :=
          { app := fun j => CommAlgCat.ofHom { __ := (s.ι.app j).hom, commutes' := hmap j }
            naturality := fun j k f => by ext x; simpa using hw f x } }
    refine ⟨(forget₂ (CommAlgCat.{v} R) CommRingCat.{v}).map (pres.isColimit.desc t), ?_, ?_⟩
    · intro j
      simp only [Functor.mapCocone_ι_app, ← Functor.map_comp]
      rw [pres.isColimit.fac t j]
      rfl
    · intro m hm
      have hmj : ∀ (j : J) (x : ↥(pres.diag.obj j)),
          m.hom ((pres.ι.app j).hom x) = (s.ι.app j).hom x := by
        intro j x
        simpa [Functor.mapCocone_ι_app] using
          DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (hm j)) x
      have hcomm : ∀ r : R, m.hom (algebraMap R ↥A r) = algebraMap R ↥s.pt r := fun r => by
        have h1 : (algebraMap R ↥A) r = (pres.ι.app j₀).hom (algebraMap R ↥(pres.diag.obj j₀) r) :=
          ((pres.ι.app j₀).hom.commutes r).symm
        rw [h1]
        conv_rhs => rw [← hmap j₀ r]
        exact hmj j₀ _
      exact congrArg (forget₂ (CommAlgCat.{v} R) CommRingCat.{v}).map
        (pres.isColimit.uniq t (CommAlgCat.ofHom { __ := m.hom, commutes' := hcomm }) fun j => by
          ext x
          exact hmj j x)
  choose l hl hl' using key
  exact ⟨l, hl, hl'⟩

/-- A ring isomorphism is of finite presentation.

Stated for a `RingEquiv` rather than obtained from `RingHom.finitePresentation_respectsIso`,
whose fields quantify over rings in a single universe. -/
public theorem finitePresentation_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) : e.toRingHom.FinitePresentation :=
  RingHom.FinitePresentation.of_surjective _ e.surjective <| by
    simpa [RingHom.ker_equiv] using! Submodule.fg_bot

/-- Finite presentation of a map of `R`-algebras is inherited by base change on the right.

This is `RingHom.Finite.tensorProductMap_id` with `RingHom.Finite` replaced by
`RingHom.FinitePresentation`, and its proof: `f` is `Algebra.ofId S S'` for the algebra structure
`f` defines, and then `f ⊗ 1` is `Algebra.TensorProduct.includeLeft` read through
`(S ⊗[R] T) ⊗[S] S' ≃ₐ S' ⊗[R] T` (`Algebra.TensorProduct.comm` followed by
`Algebra.TensorProduct.cancelBaseChange`), so that it is the base change of `S → S'` along
`S → S ⊗[R] T`. -/
@[ega "IV 1.4.1" "more general"]
public theorem finitePresentation_tensorProductMap_id
    {S S' T : Type*} [CommRing S] [CommRing T] [CommRing S']
    [Algebra R S] [Algebra R T] [Algebra R S']
    {f : S →ₐ[R] S'} (hf : f.toRingHom.FinitePresentation) :
    (Algebra.TensorProduct.map f (AlgHom.id R T)).toRingHom.FinitePresentation := by
  let := f.toRingHom.toAlgebra
  have := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  have : Algebra.FinitePresentation S S' := RingHom.finitePresentation_algebraMap.mp hf
  change (Algebra.TensorProduct.map (Algebra.ofId S S')
    (AlgHom.id R T)).toRingHom.FinitePresentation
  convert_to (((Algebra.TensorProduct.comm _ _ _).trans
      (Algebra.TensorProduct.cancelBaseChange R S S S' T)).toAlgHom.comp
    Algebra.TensorProduct.includeLeft).toRingHom.FinitePresentation
  · ext <;> simp [Algebra.smul_def]
  · exact (finitePresentation_ringEquiv _).comp
      (RingHom.finitePresentation_algebraMap.mpr inferInstance)

/-- Finite presentation of a map of `R`-algebras is inherited by its base changes.

The map `1 ⊗ φ` is `φ ⊗ 1` conjugated by `Algebra.TensorProduct.comm`, so this is
`finitePresentation_tensorProductMap_id` together with
`RingHom.FinitePresentation.comp`. Transport along the two commutation isomorphisms must be done
with `finitePresentation_ringEquiv`, not with `RingHom.finitePresentation_respectsIso`: the latter
quantifies over rings in a single universe, while `S`, `B` and `C` here live in three. -/
@[ega "IV 1.4.1" "more general"]
public theorem finitePresentation_baseChange (S : Type*) [CommRing S] [Algebra R S]
    {B C : Type*} [CommRing B] [CommRing C] [Algebra R B] [Algebra R C] (φ : B →ₐ[R] C)
    (hφ : φ.toRingHom.FinitePresentation) :
    (Algebra.TensorProduct.map (AlgHom.id R S) φ).toRingHom.FinitePresentation := by
  have key : (Algebra.TensorProduct.map (AlgHom.id R S) φ).toRingHom =
      ((Algebra.TensorProduct.comm R C S).toAlgHom.comp
        ((Algebra.TensorProduct.map φ (AlgHom.id R S)).comp
          (Algebra.TensorProduct.comm R S B).toAlgHom)).toRingHom := by
    congr 1
    ext <;> simp
  rw [key]
  exact ((finitePresentation_ringEquiv (Algebra.TensorProduct.comm R C S).toRingEquiv).comp
    (finitePresentation_tensorProductMap_id (T := S) hφ)).comp
      (finitePresentation_ringEquiv (Algebra.TensorProduct.comm R S B).toRingEquiv)

section FormallySmoothCriterion

open MvPolynomial

/-- A quotient of a polynomial ring is formally smooth over the base exactly when the projection
`P ⧸ K ^ 2 → P ⧸ K` admits an algebra section, spelled out on the variables: there are elements
`y_k` congruent to `X k` modulo `K` at which every element of `K` vanishes modulo `K ^ 2`.

This is the source's criterion for smoothness of `B[x_1, …, x_n]/(f_1, …, f_m)`: writing
`y_k = X k - ξ_k` with `ξ_k ∈ K`, the second condition reads
`∑_k (∂f_j/∂x_k) ξ_k = f_j mod K ^ 2` by the first-order Taylor expansion, and it is the form
used here because it survives a change of the base ring verbatim. -/
public theorem formallySmooth_quotient_iff {S : Type*} [CommRing S] {σ : Type*}
    (K : Ideal (MvPolynomial σ S)) :
    Algebra.FormallySmooth S (MvPolynomial σ S ⧸ K) ↔
      ∃ y : σ → MvPolynomial σ S, (∀ k, y k - X k ∈ K) ∧ ∀ g ∈ K, aeval y g ∈ K ^ 2 := by
  have hk : RingHom.ker (Ideal.Quotient.mkₐ S K).toRingHom = K := Ideal.mk_ker
  constructor
  · intro h
    obtain ⟨g, hg⟩ := (Algebra.FormallySmooth.iff_split_surjection
      (Ideal.Quotient.mkₐ S K) Ideal.Quotient.mk_surjective).mp h
    choose y hy using fun k : σ =>
      Ideal.Quotient.mk_surjective (I := RingHom.ker (Ideal.Quotient.mkₐ S K).toRingHom ^ 2)
        (g (Ideal.Quotient.mk K (X k)))
    have hcomp : (Ideal.Quotient.mkₐ S
        (RingHom.ker (Ideal.Quotient.mkₐ S K).toRingHom ^ 2)).comp (aeval y) =
        g.comp (Ideal.Quotient.mkₐ S K) := by
      refine MvPolynomial.algHom_ext fun k => ?_
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Ideal.Quotient.mkₐ_eq_mk]
      exact hy k
    refine ⟨y, fun k => ?_, fun p hp => ?_⟩
    · have h1 := AlgHom.congr_fun hg (Ideal.Quotient.mk K (X k))
      rw [AlgHom.comp_apply, ← hy k, AlgHom.kerSquareLift_mk] at h1
      exact Ideal.Quotient.eq.mp h1
    · have h2 := AlgHom.congr_fun hcomp p
      rw [AlgHom.comp_apply, AlgHom.comp_apply,
        show (Ideal.Quotient.mkₐ S K) p = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hp,
        map_zero] at h2
      rw [← hk]
      exact Ideal.Quotient.eq_zero_iff_mem.mp h2
  · rintro ⟨y, hy1, hy2⟩
    have hmk : (Ideal.Quotient.mkₐ S K).comp (aeval y) = Ideal.Quotient.mkₐ S K := by
      refine MvPolynomial.algHom_ext fun k => ?_
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Ideal.Quotient.mkₐ_eq_mk]
      exact Ideal.Quotient.eq.mpr (hy1 k)
    refine Algebra.FormallySmooth.of_split (Ideal.Quotient.mkₐ S K)
      (Ideal.Quotient.liftₐ K ((Ideal.Quotient.mkₐ S _).comp (aeval y)) fun p hp => ?_) ?_
    · rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, hk]
      exact hy2 p hp
    · refine AlgHom.ext fun x => ?_
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      simp only [AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.liftₐ_apply]
      exact AlgHom.congr_fun hmk p

/-- A quotient of a polynomial ring by the ideal generated by a family `f` is formally smooth over
the base exactly when there are elements `y_k` congruent to `X k` modulo the ideal at which every
`f j` vanishes modulo its square. This is `formallySmooth_quotient_iff` with the vanishing
condition tested on the generators only, which is the form that is a finite conjunction. -/
public theorem formallySmooth_quotient_span_iff {S : Type*} [CommRing S] {σ ι : Type*}
    (f : ι → MvPolynomial σ S) :
    Algebra.FormallySmooth S (MvPolynomial σ S ⧸ Ideal.span (Set.range f)) ↔
      ∃ y : σ → MvPolynomial σ S, (∀ k, y k - X k ∈ Ideal.span (Set.range f)) ∧
        ∀ j, aeval y (f j) ∈ Ideal.span (Set.range f) ^ 2 := by
  rw [formallySmooth_quotient_iff]
  refine exists_congr fun y => and_congr_right fun _ =>
    ⟨fun h j => h _ (Ideal.subset_span ⟨j, rfl⟩), fun h p hp => ?_⟩
  induction hp using Submodule.span_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact h j
  | zero => simp
  | add a b _ _ ha hb => simpa using add_mem ha hb
  | smul c a _ ha => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ ha

end FormallySmoothCriterion

section Bookkeeping

variable {J : Type w} [Category.{t} J] [IsFiltered J]

/-- A finite conjunction of properties, each of which holds after some morphism out of `i` and
persists along further morphisms, holds after a single morphism out of `i`. This is how finitely
many elements of a filtered colimit, and finitely many identities between them, are brought to one
stage of the diagram. -/
public lemma exists_forall_mem_of_forall_exists {i : J} {ι : Type*}
    (Q : ∀ k : J, (i ⟶ k) → ι → Prop)
    (hmono : ∀ {k l : J} (u : i ⟶ k) (v : k ⟶ l) (a : ι), Q k u a → Q l (u ≫ v) a) :
    ∀ s : Finset ι, (∀ a ∈ s, ∃ (k : J) (u : i ⟶ k), Q k u a) →
      ∃ (k : J) (u : i ⟶ k), ∀ a ∈ s, Q k u a := by
  classical
  intro s
  induction s using Finset.induction with
  | empty => exact fun _ => ⟨i, 𝟙 i, by simp⟩
  | insert a s _ ih =>
      intro h
      obtain ⟨k, u, hk⟩ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
      obtain ⟨k', u', hk'⟩ := h a (Finset.mem_insert_self a s)
      obtain ⟨l, v, v', hv⟩ := IsFiltered.span u u'
      refine ⟨l, u ≫ v, fun b hb => ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hb
      · rw [hv]; exact hmono u' v' b hk'
      · exact hmono u v b (hk b hb)

/-- A finite family of properties, each holding at some object and persisting along morphisms,
holds at a single object. -/
public lemma exists_forall_of_finite {ι : Type*} [Finite ι] (Pr : J → ι → Prop)
    (hmono : ∀ {i k : J}, (i ⟶ k) → ∀ a : ι, Pr i a → Pr k a) (h : ∀ a, ∃ i, Pr i a) :
    ∃ i, ∀ a, Pr i a := by
  classical
  have := Fintype.ofFinite ι
  choose g hg using h
  obtain ⟨S, hS⟩ := IsFiltered.sup_objs_exists (Finset.image g Finset.univ)
  refine ⟨S, fun a => ?_⟩
  obtain ⟨u⟩ := hS (Finset.mem_image_of_mem g (Finset.mem_univ a))
  exact hmono u a (hg a)

end Bookkeeping

section Diagram

variable {J : Type w} [Category.{t} J] {A : CommAlgCat.{v} R} (pres : ColimitPresentation J A)

/-- The coprojection at `k` undoes a transition map of the diagram: `ιₖ (Dₘ x) = ιᵢ x`. -/
public lemma app_map_apply {i k : J} (f : i ⟶ k) (x : ↥(pres.diag.obj i)) :
    (pres.ι.app k).hom ((pres.diag.map f).hom x) = (pres.ι.app i).hom x := by
  conv_rhs => rw [← pres.cocone.w f]
  simp

/-- The transition map of a composite, as a linear map, is the composite of the transition maps. -/
public lemma toLinearMap_map_comp {i j k : J} (f : i ⟶ j) (g : j ⟶ k) :
    (pres.diag.map (f ≫ g)).hom.toLinearMap =
      (pres.diag.map g).hom.toLinearMap ∘ₗ (pres.diag.map f).hom.toLinearMap := by
  ext x; simp

/-- Tensoring the transition map of a composite with `M` is tensoring each transition map in
turn. -/
public lemma rTensor_map_comp (M : Type*) [AddCommGroup M] [Module R M] {i j k : J}
    (f : i ⟶ j) (g : j ⟶ k) (w : ↥(pres.diag.obj i) ⊗[R] M) :
    LinearMap.rTensor M (pres.diag.map (f ≫ g)).hom.toLinearMap w =
      LinearMap.rTensor M (pres.diag.map g).hom.toLinearMap
        (LinearMap.rTensor M (pres.diag.map f).hom.toLinearMap w) := by
  rw [toLinearMap_map_comp pres f g, LinearMap.rTensor_comp_apply]

/-- After tensoring with `M`, the coprojection at `k` undoes a transition map of the diagram. -/
public lemma rTensor_app_map (M : Type*) [AddCommGroup M] [Module R M] {i k : J} (f : i ⟶ k)
    (w : ↥(pres.diag.obj i) ⊗[R] M) :
    LinearMap.rTensor M (pres.ι.app k).hom.toLinearMap
        (LinearMap.rTensor M (pres.diag.map f).hom.toLinearMap w) =
      LinearMap.rTensor M (pres.ι.app i).hom.toLinearMap w := by
  have h : (pres.ι.app i).hom.toLinearMap =
      (pres.ι.app k).hom.toLinearMap ∘ₗ (pres.diag.map f).hom.toLinearMap := by
    ext x; exact (app_map_apply pres f x).symm
  rw [h, LinearMap.rTensor_comp_apply]

/-- The image of a stage in `A` is contained in the image of any later stage. -/
public lemma range_le_range {i k : J} (f : i ⟶ k) :
    LinearMap.range (pres.ι.app i).hom.toLinearMap ≤
      LinearMap.range (pres.ι.app k).hom.toLinearMap := by
  rintro _ ⟨x, rfl⟩
  exact ⟨(pres.diag.map f).hom x, app_map_apply pres f x⟩

/-- The coprojection at `k` composed with a transition map `i ⟶ k` is the coprojection at `i`. -/
public lemma app_comp_map {i k : J} (u : i ⟶ k) :
    (pres.ι.app k).hom.comp (pres.diag.map u).hom = (pres.ι.app i).hom :=
  AlgHom.ext fun x => app_map_apply pres u x

/-- The transition map of a composite is the composite of the transition maps. -/
public lemma map_comp_hom {i j k : J} (u : i ⟶ j) (w : j ⟶ k) :
    (pres.diag.map (u ≫ w)).hom = (pres.diag.map w).hom.comp (pres.diag.map u).hom :=
  AlgHom.ext fun x => by simp

end Diagram

section Descent

variable {J : Type w} [Category.{t} J] [IsFiltered J] {A : CommAlgCat.{v} R}
  (pres : ColimitPresentation J A)
  [PreservesColimit (pres.diag ⋙ forget₂ (CommAlgCat.{v} R) CommRingCat.{v})
    (forget CommRingCat)]

/-- A colimit presentation of `A` in `CommAlgCat R` whose colimit is computed on underlying sets,
read on underlying sets. -/
public noncomputable def isColimitForget :
    IsColimit ((forget CommRingCat.{v}).mapCocone
      ((forget₂ (CommAlgCat.{v} R) CommRingCat.{v}).mapCocone pres.cocone)) :=
  isColimitOfPreserves _ (isColimitForget₂ pres)

/-- Every element of `A` comes from some stage of the diagram. -/
public lemma exists_app_eq (a : ↥A) :
    ∃ (i : J) (x : ↥(pres.diag.obj i)), (pres.ι.app i).hom x = a := by
  obtain ⟨i, x, hx⟩ := Types.jointly_surjective_of_isColimit (isColimitForget pres) a
  exact ⟨i, x, hx⟩

/-- An element of a stage of the diagram that dies in `A` already dies at a later stage. -/
public lemma exists_map_eq_zero {i : J} (x : ↥(pres.diag.obj i))
    (hx : (pres.ι.app i).hom x = 0) :
    ∃ (k : J) (f : i ⟶ k), (pres.diag.map f).hom x = 0 := by
  have h : (pres.ι.app i).hom x = (pres.ι.app i).hom 0 := by rw [hx, map_zero]
  obtain ⟨k, f, hf⟩ :=
    (Types.FilteredColimit.isColimit_eq_iff' (isColimitForget pres) x 0).mp h
  exact ⟨k, f, by simpa using hf⟩

/-- The images of the stages of the diagram span `A`. -/
public lemma iSup_range_eq_top :
    (⨆ i : J, LinearMap.range (pres.ι.app i).hom.toLinearMap : Submodule R ↥A) = ⊤ := by
  refine eq_top_iff.mpr fun a _ => ?_
  obtain ⟨i, x, hx⟩ := exists_app_eq pres a
  exact Submodule.mem_iSup_of_mem i ⟨x, hx⟩

/-- A finitely generated submodule of `A` is contained in the image of some stage. -/
public lemma exists_le_range_of_fg (N : Submodule R ↥A) (hN : N.FG) :
    ∃ i : J, N ≤ LinearMap.range (pres.ι.app i).hom.toLinearMap := by
  obtain ⟨s, hs⟩ := ((Submodule.fg_iff_compact N).mp hN).exists_finset_of_le_iSup _
    (by rw [iSup_range_eq_top pres]; exact le_top)
  obtain ⟨S, hS⟩ := IsFiltered.sup_objs_exists s
  refine ⟨S, hs.trans (iSup_le fun i => iSup_le fun hi => ?_)⟩
  obtain ⟨f⟩ := hS hi
  exact range_le_range pres f

/-- Every element of `A ⊗[R] M` comes from some stage of the diagram. -/
public lemma exists_rTensor_eq (M : Type*) [AddCommGroup M] [Module R M] (z : ↥A ⊗[R] M) :
    ∃ (i : J) (w : ↥(pres.diag.obj i) ⊗[R] M),
      LinearMap.rTensor M (pres.ι.app i).hom.toLinearMap w = z := by
  induction z using TensorProduct.inductionOn with
  | tmul a m =>
      obtain ⟨i, x, hx⟩ := exists_app_eq pres a
      exact ⟨i, x ⊗ₜ m, by simp [hx]⟩
  | add z₁ z₂ h₁ h₂ =>
      obtain ⟨i₁, w₁, hw₁⟩ := h₁
      obtain ⟨i₂, w₂, hw₂⟩ := h₂
      refine ⟨IsFiltered.max i₁ i₂,
        LinearMap.rTensor M (pres.diag.map (IsFiltered.leftToMax i₁ i₂)).hom.toLinearMap w₁ +
          LinearMap.rTensor M (pres.diag.map (IsFiltered.rightToMax i₁ i₂)).hom.toLinearMap w₂,
        ?_⟩
      rw [map_add, rTensor_app_map pres M _ w₁, rTensor_app_map pres M _ w₂, hw₁, hw₂]

/-- An element of `ker ιₖ ⊗[R] M` dies at some later stage after being sent to `Aₖ ⊗[R] M`. -/
public lemma exists_map_rTensor_subtype_eq_zero (M : Type*) [AddCommGroup M] [Module R M]
    {k : J} (u : ↥(LinearMap.ker (pres.ι.app k).hom.toLinearMap) ⊗[R] M) :
    ∃ (k' : J) (g : k ⟶ k'), LinearMap.rTensor M (pres.diag.map g).hom.toLinearMap
      (LinearMap.rTensor M (LinearMap.ker (pres.ι.app k).hom.toLinearMap).subtype u) = 0 := by
  induction u using TensorProduct.inductionOn with
  | tmul c m =>
      obtain ⟨k', g, hg⟩ := exists_map_eq_zero pres c.1 c.2
      exact ⟨k', g, by simp [hg]⟩
  | add u₁ u₂ h₁ h₂ =>
      obtain ⟨k₁, g₁, hg₁⟩ := h₁
      obtain ⟨k₂, g₂, hg₂⟩ := h₂
      obtain ⟨l, m₁, m₂, hm⟩ := IsFiltered.span g₁ g₂
      refine ⟨l, g₁ ≫ m₁, ?_⟩
      rw [map_add, map_add, rTensor_map_comp pres M g₁ m₁, hg₁, map_zero, zero_add]
      rw [hm, rTensor_map_comp pres M g₂ m₂, hg₂, map_zero]

/-- An element of `Aᵢ ⊗[R] M` that dies in `A ⊗[R] M` already dies at a later stage. -/
public lemma exists_map_rTensor_eq_zero (M : Type*) [AddCommGroup M] [Module R M] {i : J}
    (w : ↥(pres.diag.obj i) ⊗[R] M)
    (hw : LinearMap.rTensor M (pres.ι.app i).hom.toLinearMap w = 0) :
    ∃ (k : J) (f : i ⟶ k),
      LinearMap.rTensor M (pres.diag.map f).hom.toLinearMap w = 0 := by
  set L : ↥(pres.diag.obj i) →ₗ[R] ↥A := (pres.ι.app i).hom.toLinearMap with hL
  set w' := LinearMap.rTensor M L.rangeRestrict w with hw'
  have hsub : LinearMap.rTensor M (LinearMap.range L).subtype w' = 0 := by
    rw [hw', ← LinearMap.rTensor_comp_apply, LinearMap.subtype_comp_rangeRestrict, hw]
  obtain ⟨N, hNfg, hNle, y, hy⟩ := Submodule.exists_fg_le_eq_rTensor_inclusion w'
  have hy0 : LinearMap.rTensor M N.subtype y = 0 := by
    rw [← Submodule.subtype_comp_inclusion N _ hNle, LinearMap.rTensor_comp_apply, ← hy, hsub]
  obtain ⟨N', hN'fg, hle', hzero⟩ :=
    hNfg.exists_rTensor_fg_inclusion_eq (M := M) (x := y) (y := 0) (by simpa using hy0)
  obtain ⟨j, hj⟩ := exists_le_range_of_fg pres N' hN'fg
  obtain ⟨k, f, hz⟩ : ∃ (k : J) (f : i ⟶ k),
      LinearMap.rTensor M (pres.ι.app k).hom.toLinearMap.rangeRestrict
        (LinearMap.rTensor M (pres.diag.map f).hom.toLinearMap w) = 0 := by
    refine ⟨IsFiltered.max i j, IsFiltered.leftToMax i j, ?_⟩
    have hkle : N' ≤ LinearMap.range (pres.ι.app (IsFiltered.max i j)).hom.toLinearMap :=
      hj.trans (range_le_range pres (IsFiltered.rightToMax i j))
    have hNk : N ≤ LinearMap.range (pres.ι.app (IsFiltered.max i j)).hom.toLinearMap :=
      hle'.trans hkle
    have hyk : LinearMap.rTensor M (Submodule.inclusion hNk) y = 0 := by
      have hfac : Submodule.inclusion hNk =
          (Submodule.inclusion hkle).comp (Submodule.inclusion hle') := rfl
      rw [hfac, LinearMap.rTensor_comp_apply, hzero, map_zero, map_zero]
    have hle2 : LinearMap.range L ≤
        LinearMap.range (pres.ι.app (IsFiltered.max i j)).hom.toLinearMap :=
      range_le_range pres (IsFiltered.leftToMax i j)
    have hmid : (pres.ι.app (IsFiltered.max i j)).hom.toLinearMap.rangeRestrict ∘ₗ
          (pres.diag.map (IsFiltered.leftToMax i j)).hom.toLinearMap =
        Submodule.inclusion hle2 ∘ₗ L.rangeRestrict := by
      ext x
      exact app_map_apply pres (IsFiltered.leftToMax i j) x
    rw [← LinearMap.rTensor_comp_apply, hmid, LinearMap.rTensor_comp_apply, ← hw', hy,
      ← LinearMap.rTensor_comp_apply]
    have hfac2 : (Submodule.inclusion hle2).comp (Submodule.inclusion hNle) =
        Submodule.inclusion hNk := rfl
    rw [hfac2, hyk]
  have hex : Function.Exact
      (LinearMap.rTensor M (LinearMap.ker (pres.ι.app k).hom.toLinearMap).subtype)
      (LinearMap.rTensor M (pres.ι.app k).hom.toLinearMap.rangeRestrict) :=
    rTensor_exact M
      (by rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype])
      (pres.ι.app k).hom.toLinearMap.surjective_rangeRestrict
  obtain ⟨u, hu⟩ := (hex _).mp hz
  obtain ⟨k', g, hg⟩ := exists_map_rTensor_subtype_eq_zero pres M u
  refine ⟨k', f ≫ g, ?_⟩
  rw [rTensor_map_comp pres M f g, ← hu, hg]

end Descent

section BaseChange

open MvPolynomial

/-- Base change of a polynomial along `B → T ⊗[R] B`, `b ↦ 1 ⊗ b`, applied to the coefficients. -/
public noncomputable def bcRight (T : Type*) [CommRing T] [Algebra R T] {B σ : Type*}
    [CommRing B] [Algebra R B] : MvPolynomial σ B →+* MvPolynomial σ (T ⊗[R] B) :=
  MvPolynomial.map (Algebra.TensorProduct.includeRight : B →ₐ[R] T ⊗[R] B).toRingHom

/-- Base change of a polynomial over a tensor product along a map of the left factor, applied to
the coefficients. -/
public noncomputable def bcMap {T T' : Type*} [CommRing T] [Algebra R T] [CommRing T']
    [Algebra R T'] (F : T →ₐ[R] T') {B σ : Type*} [CommRing B] [Algebra R B] :
    MvPolynomial σ (T ⊗[R] B) →+* MvPolynomial σ (T' ⊗[R] B) :=
  MvPolynomial.map (Algebra.TensorProduct.map F (AlgHom.id R B)).toRingHom

variable {B : Type*} [CommRing B] [Algebra R B] {σ : Type*}

/-- `bcRight` sends a variable to the same variable. -/
public lemma bcRight_X (T : Type*) [CommRing T] [Algebra R T] (k : σ) :
    bcRight (R := R) T (X k : MvPolynomial σ B) = X k :=
  MvPolynomial.map_X _ _

/-- `bcRight` sends a constant `b` to the constant `1 ⊗ b`. -/
public lemma bcRight_C (T : Type*) [CommRing T] [Algebra R T] (b : B) :
    bcRight (R := R) T (MvPolynomial.C b : MvPolynomial σ B) = MvPolynomial.C (1 ⊗ₜ[R] b) :=
  MvPolynomial.map_C _ _

/-- The coefficients of `bcRight T p` are `1 ⊗` the coefficients of `p`. -/
public lemma coeff_bcRight (T : Type*) [CommRing T] [Algebra R T] (p : MvPolynomial σ B)
    (e : σ →₀ ℕ) : (bcRight (R := R) T p).coeff e = 1 ⊗ₜ[R] p.coeff e :=
  MvPolynomial.coeff_map _ _ _

/-- The base change of an algebra map on a tensor product is, on the underlying modules, the
tensor product of the map with the identity. -/
public lemma map_id_eq_rTensor {T T' : Type*} [CommRing T] [Algebra R T] [CommRing T']
    [Algebra R T'] (F : T →ₐ[R] T') (x : T ⊗[R] B) :
    Algebra.TensorProduct.map F (AlgHom.id R B) x = LinearMap.rTensor B F.toLinearMap x := by
  induction x using TensorProduct.inductionOn with
  | tmul t b => simp
  | add x y hx hy => simp [hx, hy]

/-- `bcMap` sends a variable to the same variable. -/
public lemma bcMap_X {T T' : Type*} [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
    (F : T →ₐ[R] T') (k : σ) : bcMap F (X k : MvPolynomial σ (T ⊗[R] B)) = X k :=
  MvPolynomial.map_X _ _

/-- The coefficients of `bcMap F p` are the images of those of `p` under `F ⊗ id`. -/
public lemma coeff_bcMap {T T' : Type*} [CommRing T] [Algebra R T] [CommRing T']
    [Algebra R T'] (F : T →ₐ[R] T') (p : MvPolynomial σ (T ⊗[R] B)) (e : σ →₀ ℕ) :
    (bcMap F p).coeff e = LinearMap.rTensor B F.toLinearMap (p.coeff e) := by
  rw [bcMap, MvPolynomial.coeff_map]
  exact map_id_eq_rTensor F _

/-- Base changing along `F` a polynomial base changed to `T` gives its base change to `T'`. -/
public lemma bcMap_bcRight {T T' : Type*} [CommRing T] [Algebra R T] [CommRing T']
    [Algebra R T'] (F : T →ₐ[R] T') (p : MvPolynomial σ B) :
    bcMap F (bcRight (R := R) T p) = bcRight T' p := by
  ext e
  rw [coeff_bcMap, coeff_bcRight, coeff_bcRight]
  simp

/-- `bcMap` is functorial: base changing along `F` and then `G` is base changing along `G ∘ F`. -/
public lemma bcMap_bcMap {T₁ T₂ T₃ : Type*} [CommRing T₁] [Algebra R T₁] [CommRing T₂]
    [Algebra R T₂] [CommRing T₃] [Algebra R T₃] (F : T₁ →ₐ[R] T₂) (G : T₂ →ₐ[R] T₃)
    (p : MvPolynomial σ (T₁ ⊗[R] B)) : bcMap G (bcMap F p) = bcMap (G.comp F) p := by
  ext e
  rw [coeff_bcMap, coeff_bcMap, coeff_bcMap, ← LinearMap.rTensor_comp_apply]
  rfl

/-- Substitution commutes with a coefficientwise ring map. -/
public lemma map_aeval_map {S S' : Type*} [CommRing S] [CommRing S'] (g : S →+* S')
    (y : σ → MvPolynomial σ S) (p : MvPolynomial σ S) :
    MvPolynomial.map g (aeval y p) =
      aeval (fun k => MvPolynomial.map g (y k)) (MvPolynomial.map g p) := by
  have h : (MvPolynomial.map g).comp (aeval y : MvPolynomial σ S →ₐ[S] MvPolynomial σ S).toRingHom =
      (aeval (fun k => MvPolynomial.map g (y k)) :
          MvPolynomial σ S' →ₐ[S'] MvPolynomial σ S').toRingHom.comp (MvPolynomial.map g) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun k => ?_) <;> simp
  exact RingHom.congr_fun h p

/-- `bcMap` commutes with substitution. -/
public lemma bcMap_aeval {T T' : Type*} [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
    (F : T →ₐ[R] T') (y : σ → MvPolynomial σ (T ⊗[R] B)) (p : MvPolynomial σ (T ⊗[R] B)) :
    bcMap F (aeval y p) = aeval (fun k => bcMap F (y k)) (bcMap F p) :=
  map_aeval_map _ y p

/-- The square of an ideal generated by a family is generated by the pairwise products. -/
public lemma sq_span_range {S ι : Type*} [CommRing S] (g : ι → S) :
    Ideal.span (Set.range g) ^ 2 = Ideal.span (Set.range fun q : ι × ι => g q.1 * g q.2) := by
  rw [pow_two, Ideal.span_mul_span]
  congr 1
  ext x
  constructor
  · rintro ⟨a, ⟨i, rfl⟩, b, ⟨j, rfl⟩, rfl⟩
    exact ⟨(i, j), rfl⟩
  · rintro ⟨⟨i, j⟩, rfl⟩
    exact ⟨g i, ⟨i, rfl⟩, g j, ⟨j, rfl⟩, rfl⟩

end BaseChange

section BaseChangePresentation

open MvPolynomial

variable {B C : Type*} [CommRing B] [CommRing C] [Algebra R B] [Algebra R C]

/-- A map of `R`-algebras of finite presentation admits a presentation by generators and relations:
a surjection onto the target from a polynomial ring in finitely many variables over the source,
whose kernel is generated by finitely many elements. -/
public lemma exists_presentation (φ : B →ₐ[R] C) (hφ : φ.toRingHom.FinitePresentation) :
    ∃ (n m : ℕ) (π : MvPolynomial (Fin n) B →ₐ[R] C) (f : Fin m → MvPolynomial (Fin n) B),
      (∀ b, π (MvPolynomial.C b) = φ b) ∧ Function.Surjective π ∧
        RingHom.ker π = Ideal.span (Set.range f) := by
  let := φ.toRingHom.toAlgebra
  have := IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  have : Algebra.FinitePresentation B C := RingHom.finitePresentation_algebraMap.mp hφ
  obtain ⟨n, ψ, hψ, hfg⟩ := Algebra.FinitePresentation.out (R := B) (A := C)
  obtain ⟨m, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hfg
  refine ⟨n, m, ψ.restrictScalars R, v, fun b => ?_, hψ, hv.symm⟩
  have h : ψ (algebraMap B (MvPolynomial (Fin n) B) b) = algebraMap B C b := ψ.commutes b
  simp only [RingHom.algebraMap_toAlgebra] at h
  simpa using h

/-- The base change to `T` of a surjection `π` presenting `C` over `B`: the ring map
`(T ⊗[R] B)[x] → T ⊗[R] C` sending `x k` to `1 ⊗ π (x k)` and a coefficient to its image under
`1 ⊗ φ`. -/
public noncomputable def bcHom (T : Type*) [CommRing T] [Algebra R T] {σ : Type*}
    (φ : B →ₐ[R] C) (π : MvPolynomial σ B →ₐ[R] C) :
    MvPolynomial σ (T ⊗[R] B) →+* T ⊗[R] C :=
  MvPolynomial.eval₂Hom (Algebra.TensorProduct.map (AlgHom.id R T) φ).toRingHom
    fun k => Algebra.TensorProduct.includeRight (π (X k))

variable {T : Type*} [CommRing T] [Algebra R T] {σ : Type*} (φ : B →ₐ[R] C)
  (π : MvPolynomial σ B →ₐ[R] C)

/-- `bcHom` sends a constant `x` to its image under `1 ⊗ φ`. -/
public lemma bcHom_C (x : T ⊗[R] B) :
    bcHom T φ π (MvPolynomial.C x) = Algebra.TensorProduct.map (AlgHom.id R T) φ x := by
  simp [bcHom]

/-- `bcHom` sends the variable `x k` to `1 ⊗ π (x k)`. -/
public lemma bcHom_X (k : σ) :
    bcHom T φ π (X k) = Algebra.TensorProduct.includeRight (π (X k)) := by
  simp [bcHom]

/-- On polynomials base changed from `B`, `bcHom` is `1 ⊗ π`. -/
public lemma bcHom_bcRight (hπC : ∀ b, π (MvPolynomial.C b) = φ b) (p : MvPolynomial σ B) :
    bcHom T φ π (bcRight (R := R) T p) = Algebra.TensorProduct.includeRight (π p) := by
  have h : (bcHom T φ π).comp (bcRight (R := R) T) =
      ((Algebra.TensorProduct.includeRight : C →ₐ[R] T ⊗[R] C).comp π).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun b => ?_) (fun k => ?_)
    · simp [bcRight_C, bcHom_C, hπC]
    · simp [bcRight_X, bcHom_X]
  exact RingHom.congr_fun h p

/-- The identification `T ⊗[R] B[x] ≃ (T ⊗[R] B)[x]` sends `1 ⊗ p` to `bcRight T p`. -/
public lemma rTensorAlgEquiv_one_tmul (p : MvPolynomial σ B) :
    MvPolynomial.rTensorAlgEquiv (R := R) (S := T) (N := B) (σ := σ) (1 ⊗ₜ[R] p) =
      bcRight (R := R) T p := by
  ext e
  rw [MvPolynomial.coeff_rTensorAlgEquiv_tmul, coeff_bcRight]

/-- The identification `T ⊗[R] B[x] ≃ (T ⊗[R] B)[x]` sends `t ⊗ 1` to the constant `t ⊗ 1`. -/
public lemma rTensorAlgEquiv_tmul_one (t : T) :
    MvPolynomial.rTensorAlgEquiv (R := R) (S := T) (N := B) (σ := σ)
        (t ⊗ₜ[R] (1 : MvPolynomial σ B)) = MvPolynomial.C (t ⊗ₜ[R] (1 : B)) := by
  classical
  ext e
  rw [MvPolynomial.coeff_rTensorAlgEquiv_tmul, MvPolynomial.coeff_C, MvPolynomial.coeff_one]
  split_ifs with he
  · rfl
  · simp

/-- Through the identification `T ⊗[R] B[x] ≃ (T ⊗[R] B)[x]`, `bcHom` is `1 ⊗ π`. -/
public lemma bcHom_rTensorAlgEquiv (hπC : ∀ b, π (MvPolynomial.C b) = φ b)
    (x : T ⊗[R] MvPolynomial σ B) :
    bcHom T φ π (MvPolynomial.rTensorAlgEquiv (R := R) (S := T) (N := B) (σ := σ) x) =
      Algebra.TensorProduct.map (AlgHom.id R T) π x := by
  induction x using TensorProduct.inductionOn with
  | tmul t p =>
      have h1 : (t ⊗ₜ[R] p : T ⊗[R] MvPolynomial σ B) =
          (t ⊗ₜ[R] (1 : MvPolynomial σ B)) * ((1 : T) ⊗ₜ[R] p) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [h1, map_mul, map_mul, rTensorAlgEquiv_tmul_one, rTensorAlgEquiv_one_tmul,
        bcHom_bcRight φ π hπC, bcHom_C]
      simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The base change `bcHom` of a surjective presentation is surjective. -/
public lemma bcHom_surjective (hπC : ∀ b, π (MvPolynomial.C b) = φ b)
    (hπ : Function.Surjective π) : Function.Surjective (bcHom T φ π) := by
  intro z
  obtain ⟨x, hx⟩ := Algebra.TensorProduct.map_surjective (AlgHom.id R T) π
    (fun t => ⟨t, rfl⟩) hπ z
  exact ⟨MvPolynomial.rTensorAlgEquiv x, by rw [bcHom_rTensorAlgEquiv φ π hπC, hx]⟩

/-- The kernel of `bcHom` is generated by the base changes of the generators of the kernel of
`π`. -/
public lemma ker_bcHom (hπC : ∀ b, π (MvPolynomial.C b) = φ b) (hπ : Function.Surjective π)
    {ι : Type*} (f : ι → MvPolynomial σ B)
    (hker : RingHom.ker π = Ideal.span (Set.range f)) :
    RingHom.ker (bcHom T φ π) = Ideal.span (Set.range fun j => bcRight (R := R) T (f j)) := by
  set Θ := MvPolynomial.rTensorAlgEquiv (R := R) (S := T) (N := B) (σ := σ) with hΘ
  refine le_antisymm (fun x hx => ?_) ?_
  · rw [RingHom.mem_ker] at hx
    have hx' : (Algebra.TensorProduct.map (AlgHom.id R T) π) (Θ.symm x) = 0 := by
      rw [← bcHom_rTensorAlgEquiv φ π hπC, hΘ, Θ.apply_symm_apply, hx]
    have hmem : Θ.symm x ∈ Ideal.map
        (Algebra.TensorProduct.includeRight :
          MvPolynomial σ B →ₐ[R] T ⊗[R] MvPolynomial σ B) (RingHom.ker π) := by
      rw [← Algebra.TensorProduct.lTensor_ker π hπ]
      exact hx'
    rw [hker, Ideal.map_span] at hmem
    have key : ∀ z ∈ Ideal.span ((Algebra.TensorProduct.includeRight :
        MvPolynomial σ B →ₐ[R] T ⊗[R] MvPolynomial σ B) '' Set.range f),
        Θ z ∈ Ideal.span (Set.range fun j => bcRight (R := R) T (f j)) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem u hu =>
          obtain ⟨p, ⟨j, rfl⟩, rfl⟩ := hu
          refine Ideal.subset_span ⟨j, ?_⟩
          rw [hΘ, Algebra.TensorProduct.includeRight_apply]
          exact (rTensorAlgEquiv_one_tmul (R := R) (T := T) (f j)).symm
      | zero => simp
      | add a b _ _ ha hb => rw [map_add]; exact Ideal.add_mem _ ha hb
      | smul c a _ ha => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ ha
    have h3 := key _ hmem
    rwa [Θ.apply_symm_apply] at h3
  · rw [Ideal.span_le]
    rintro z ⟨j, rfl⟩
    have hfj : π (f j) = 0 :=
      RingHom.mem_ker.mp (by rw [hker]; exact Ideal.subset_span ⟨j, rfl⟩)
    simp only [SetLike.mem_coe, RingHom.mem_ker, bcHom_bcRight φ π hπC, hfj, map_zero]

/-- The criterion for formal smoothness of the base change to `T`, read off a presentation of `C`
over `B`: there are elements `y k` congruent to `x k` modulo the base changed relations at which
every base changed relation vanishes to second order. -/
public theorem formallySmooth_bcHom_iff {n m : ℕ} (φ : B →ₐ[R] C)
    (π : MvPolynomial (Fin n) B →ₐ[R] C) (hπC : ∀ b, π (MvPolynomial.C b) = φ b)
    (hπ : Function.Surjective π) (f : Fin m → MvPolynomial (Fin n) B)
    (hker : RingHom.ker π = Ideal.span (Set.range f))
    (T : Type*) [CommRing T] [Algebra R T] :
    (Algebra.TensorProduct.map (AlgHom.id R T) φ).toRingHom.FormallySmooth ↔
      ∃ y : Fin n → MvPolynomial (Fin n) (T ⊗[R] B),
        (∀ k, y k - X k ∈ Ideal.span (Set.range fun j => bcRight (R := R) T (f j))) ∧
        ∀ j, aeval y (bcRight (R := R) T (f j)) ∈
          Ideal.span (Set.range fun j => bcRight (R := R) T (f j)) ^ 2 := by
  let _ : Algebra (T ⊗[R] B) (T ⊗[R] C) :=
    (Algebra.TensorProduct.map (AlgHom.id R T) φ).toRingHom.toAlgebra
  have halg : (algebraMap (T ⊗[R] B) (T ⊗[R] C) : (T ⊗[R] B) →+* T ⊗[R] C) =
      (Algebra.TensorProduct.map (AlgHom.id R T) φ).toRingHom :=
    RingHom.algebraMap_toAlgebra _
  let p : MvPolynomial (Fin n) (T ⊗[R] B) →ₐ[T ⊗[R] B] T ⊗[R] C :=
    { __ := bcHom T φ π
      commutes' := fun s => by
        rw [halg, MvPolynomial.algebraMap_eq]
        exact bcHom_C φ π s }
  have e : (MvPolynomial (Fin n) (T ⊗[R] B) ⧸
      Ideal.span (Set.range fun j => bcRight (R := R) T (f j))) ≃ₐ[T ⊗[R] B] T ⊗[R] C := by
    rw [← (ker_bcHom φ π hπC hπ f hker : RingHom.ker p = _)]
    exact Ideal.quotientKerAlgEquivOfSurjective (f := p) (bcHom_surjective φ π hπC hπ)
  rw [← formallySmooth_quotient_span_iff]
  change Algebra.FormallySmooth (T ⊗[R] B) (T ⊗[R] C) ↔ _
  exact ⟨fun _ => .of_equiv e.symm, fun _ => .of_equiv e⟩

end BaseChangePresentation

section PolynomialDescent

open MvPolynomial

variable {J : Type w} [Category.{t} J] [IsFiltered J] {A : CommAlgCat.{v} R}
  (pres : ColimitPresentation J A)
  [PreservesColimit (pres.diag ⋙ forget₂ (CommAlgCat.{v} R) CommRingCat.{v})
    (forget CommRingCat)]
  {B : Type*} [CommRing B] [Algebra R B] {σ : Type*}

/-- Every polynomial with coefficients in `A ⊗[R] B` comes from a stage of the diagram. -/
public lemma exists_bcMap_eq (z : MvPolynomial σ (↥A ⊗[R] B)) :
    ∃ (i : J) (z' : MvPolynomial σ (↥(pres.diag.obj i) ⊗[R] B)),
      bcMap (pres.ι.app i).hom z' = z := by
  induction z using MvPolynomial.induction_on with
  | C a =>
      obtain ⟨i, x, hx⟩ := exists_rTensor_eq pres B a
      refine ⟨i, MvPolynomial.C x, ?_⟩
      rw [bcMap, MvPolynomial.map_C, ← hx]
      exact congrArg MvPolynomial.C (map_id_eq_rTensor _ x)
  | add p q hp hq =>
      obtain ⟨i₁, p', hp'⟩ := hp
      obtain ⟨i₂, q', hq'⟩ := hq
      refine ⟨IsFiltered.max i₁ i₂,
        bcMap (pres.diag.map (IsFiltered.leftToMax i₁ i₂)).hom p' +
          bcMap (pres.diag.map (IsFiltered.rightToMax i₁ i₂)).hom q', ?_⟩
      rw [map_add, bcMap_bcMap, bcMap_bcMap, app_comp_map, app_comp_map, hp', hq']
  | mul_X p k hp =>
      obtain ⟨i, p', hp'⟩ := hp
      exact ⟨i, p' * X k, by rw [map_mul, hp', bcMap_X]⟩

/-- A finite family of polynomials with coefficients in `A ⊗[R] B` comes from a single stage. -/
public lemma exists_forall_bcMap_eq {ι : Type*} [Finite ι]
    (z : ι → MvPolynomial σ (↥A ⊗[R] B)) :
    ∃ (i : J) (z' : ι → MvPolynomial σ (↥(pres.diag.obj i) ⊗[R] B)),
      ∀ a, bcMap (pres.ι.app i).hom (z' a) = z a := by
  obtain ⟨i, hi⟩ := exists_forall_of_finite
    (fun i a => ∃ w : MvPolynomial σ (↥(pres.diag.obj i) ⊗[R] B),
      bcMap (pres.ι.app i).hom w = z a)
    (fun {i k} u a h => by
      obtain ⟨w, hw⟩ := h
      exact ⟨bcMap (pres.diag.map u).hom w, by rw [bcMap_bcMap, app_comp_map, hw]⟩)
    (fun a => exists_bcMap_eq pres (z a))
  choose z' hz' using hi
  exact ⟨i, z', hz'⟩

/-- A polynomial at a stage of the diagram that dies over `A` already dies at a later stage. -/
public lemma exists_bcMap_eq_zero {i : J} (z : MvPolynomial σ (↥(pres.diag.obj i) ⊗[R] B))
    (hz : bcMap (pres.ι.app i).hom z = 0) :
    ∃ (k : J) (u : i ⟶ k), bcMap (pres.diag.map u).hom z = 0 := by
  obtain ⟨k, u, hu⟩ := exists_forall_mem_of_forall_exists
    (fun k (u : i ⟶ k) (e : σ →₀ ℕ) =>
      LinearMap.rTensor B (pres.diag.map u).hom.toLinearMap (z.coeff e) = 0)
    (fun {k l} u w e h => by rw [rTensor_map_comp pres B u w, h, map_zero])
    z.support
    (fun e _ => exists_map_rTensor_eq_zero pres B (z.coeff e) (by
      have h := congrArg (fun q : MvPolynomial σ _ => q.coeff e) hz
      rwa [coeff_bcMap, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h))
  refine ⟨k, u, MvPolynomial.ext _ _ fun e => ?_⟩
  rw [coeff_bcMap, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases he : e ∈ z.support
  · exact hu e he
  · rw [MvPolynomial.notMem_support_iff.mp he, map_zero]

/-- A finite family of polynomials at a stage of the diagram, all dying over `A`, all die at a
single later stage. -/
public lemma exists_forall_bcMap_eq_zero {ι : Type*} [Finite ι] {i : J}
    (z : ι → MvPolynomial σ (↥(pres.diag.obj i) ⊗[R] B))
    (hz : ∀ a, bcMap (pres.ι.app i).hom (z a) = 0) :
    ∃ (k : J) (u : i ⟶ k), ∀ a, bcMap (pres.diag.map u).hom (z a) = 0 := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨k, u, hu⟩ := exists_forall_mem_of_forall_exists
    (fun k (u : i ⟶ k) (a : ι) => bcMap (pres.diag.map u).hom (z a) = 0)
    (fun {k l} u w a h => by rw [map_comp_hom, ← bcMap_bcMap, h, map_zero])
    Finset.univ (fun a _ => exists_bcMap_eq_zero pres (z a) (hz a))
  exact ⟨k, u, fun a => hu a (Finset.mem_univ a)⟩

/-- The smoothness criterion for the base change to `A` descends to a stage of the diagram. -/
public lemma exists_criterion_of_criterion {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) B)
    (y : Fin n → MvPolynomial (Fin n) (↥A ⊗[R] B))
    (hy1 : ∀ k, y k - X k ∈ Ideal.span (Set.range fun j => bcRight (R := R) (↥A) (f j)))
    (hy2 : ∀ j, aeval y (bcRight (R := R) (↥A) (f j)) ∈
      Ideal.span (Set.range fun j => bcRight (R := R) (↥A) (f j)) ^ 2) :
    ∃ (i : J) (y' : Fin n → MvPolynomial (Fin n) (↥(pres.diag.obj i) ⊗[R] B)),
      (∀ k, y' k - X k ∈
          Ideal.span (Set.range fun j => bcRight (R := R) (↥(pres.diag.obj i)) (f j))) ∧
        ∀ j, aeval y' (bcRight (R := R) (↥(pres.diag.obj i)) (f j)) ∈
          Ideal.span (Set.range fun j => bcRight (R := R) (↥(pres.diag.obj i)) (f j)) ^ 2 := by
  classical
  choose c hc using fun k => Ideal.mem_span_range_iff_exists_fun.mp (hy1 k)
  have hy2' : ∀ j, aeval y (bcRight (R := R) (↥A) (f j)) ∈
      Ideal.span (Set.range fun q : Fin m × Fin m =>
        bcRight (R := R) (↥A) (f q.1) * bcRight (R := R) (↥A) (f q.2)) := by
    intro j
    rw [← sq_span_range (fun j => bcRight (R := R) (↥A) (f j))]
    exact hy2 j
  choose d hd using fun j => Ideal.mem_span_range_iff_exists_fun.mp (hy2' j)
  obtain ⟨i, Z, hZ⟩ := exists_forall_bcMap_eq pres
    (Sum.elim y (Sum.elim (fun q : Fin n × Fin m => c q.1 q.2)
      (fun q : Fin m × Fin m × Fin m => d q.1 (q.2.1, q.2.2))))
  have hZy : ∀ k, bcMap (pres.ι.app i).hom (Z (Sum.inl k)) = y k := fun k => hZ (Sum.inl k)
  have hZc : ∀ k j, bcMap (pres.ι.app i).hom (Z (Sum.inr (Sum.inl (k, j)))) = c k j :=
    fun k j => hZ (Sum.inr (Sum.inl (k, j)))
  have hZd : ∀ j (q : Fin m × Fin m),
      bcMap (pres.ι.app i).hom (Z (Sum.inr (Sum.inr (j, q.1, q.2)))) = d j q :=
    fun j q => hZ (Sum.inr (Sum.inr (j, q.1, q.2)))
  set E : Fin n ⊕ Fin m → MvPolynomial (Fin n) (↥(pres.diag.obj i) ⊗[R] B) :=
    Sum.elim
      (fun k => Z (Sum.inl k) - X k -
        ∑ j, Z (Sum.inr (Sum.inl (k, j))) * bcRight (R := R) (↥(pres.diag.obj i)) (f j))
      (fun j => aeval (fun k => Z (Sum.inl k))
          (bcRight (R := R) (↥(pres.diag.obj i)) (f j)) -
        ∑ q : Fin m × Fin m, Z (Sum.inr (Sum.inr (j, q.1, q.2))) *
          (bcRight (R := R) (↥(pres.diag.obj i)) (f q.1) *
            bcRight (R := R) (↥(pres.diag.obj i)) (f q.2)))
    with hE
  have hEzero : ∀ a, bcMap (pres.ι.app i).hom (E a) = 0 := by
    intro a
    cases a with
    | inl k =>
        simp only [hE, Sum.elim_inl, map_sub, map_sum, map_mul, bcMap_X, bcMap_bcRight, hZy, hZc]
        rw [sub_eq_zero]
        simpa [smul_eq_mul] using (hc k).symm
    | inr j =>
        simp only [hE, Sum.elim_inr, map_sub, map_sum, map_mul, bcMap_aeval, bcMap_bcRight,
          hZy, hZd]
        rw [sub_eq_zero]
        simpa [smul_eq_mul] using (hd j).symm
  obtain ⟨k, u, hku⟩ := exists_forall_bcMap_eq_zero pres E hEzero
  refine ⟨k, fun k' => bcMap (pres.diag.map u).hom (Z (Sum.inl k')), fun k' => ?_, fun j => ?_⟩
  · refine Ideal.mem_span_range_iff_exists_fun.mpr
      ⟨fun j => bcMap (pres.diag.map u).hom (Z (Sum.inr (Sum.inl (k', j)))), ?_⟩
    have h := hku (Sum.inl k')
    simp only [hE, Sum.elim_inl, map_sub, map_sum, map_mul, bcMap_X, bcMap_bcRight] at h
    rw [sub_eq_zero] at h
    simpa [smul_eq_mul] using h.symm
  · rw [sq_span_range (fun j => bcRight (R := R) (↥(pres.diag.obj k)) (f j))]
    refine Ideal.mem_span_range_iff_exists_fun.mpr
      ⟨fun q : Fin m × Fin m =>
        bcMap (pres.diag.map u).hom (Z (Sum.inr (Sum.inr (j, q.1, q.2)))), ?_⟩
    have h := hku (Sum.inr j)
    simp only [hE, Sum.elim_inr, map_sub, map_sum, map_mul, bcMap_aeval, bcMap_bcRight] at h
    rw [sub_eq_zero] at h
    simpa [smul_eq_mul] using h.symm

end PolynomialDescent

/-- The content of Stacks 0C0B: formal smoothness of the base change to the colimit is already
achieved at some stage of the diagram. -/
public theorem exists_formallySmooth {J : Type w} [Category.{t} J] [IsFiltered J]
    {A : CommAlgCat.{v} R} (pres : ColimitPresentation J A)
    [PreservesColimit (pres.diag ⋙ forget₂ (CommAlgCat.{v} R) CommRingCat.{v})
      (forget CommRingCat)]
    {B C : Type*} [CommRing B] [CommRing C] [Algebra R B] [Algebra R C] (φ : B →ₐ[R] C)
    (hφ : φ.toRingHom.FinitePresentation)
    (hA : (Algebra.TensorProduct.map (AlgHom.id R ↥A) φ).toRingHom.FormallySmooth) :
    ∃ i : J,
      (Algebra.TensorProduct.map (AlgHom.id R ↥(pres.diag.obj i)) φ).toRingHom.FormallySmooth := by
  obtain ⟨n, m, π, f, hπC, hπ, hker⟩ := exists_presentation φ hφ
  obtain ⟨y, hy1, hy2⟩ := (formallySmooth_bcHom_iff φ π hπC hπ f hker ↥A).mp hA
  obtain ⟨i, y', hy'1, hy'2⟩ := exists_criterion_of_criterion pres f y hy1 hy2
  exact ⟨i, (formallySmooth_bcHom_iff φ π hπC hπ f hker _).mpr ⟨y', hy'1, hy'2⟩⟩

/-- **Smoothness spreads out in a filtered colimit of base rings.** Let `A` be the colimit of a
filtered diagram of `R`-algebras `Aᵢ`, computed on underlying sets, and let `φ : B →ₐ[R] C` be of
finite presentation. If the base change `1 ⊗ φ : A ⊗[R] B → A ⊗[R] C` is smooth, then
`1 ⊗ φ : Aᵢ ⊗[R] B → Aᵢ ⊗[R] C` is smooth for some `i`. -/
@[stacks 0C0B "The source's `A_0` is the base ring `R` and its index set restricted to `i ≥ 0`,
which is cofinal, is the diagram; `A = colim A_i` is `Limits.ColimitPresentation J A` in
`CommAlgCat R` over a filtered `J` whose colimit is computed on underlying sets, and the base
change of `φ` is Mathlib's `Algebra.TensorProduct.map (AlgHom.id R _) φ`. Smooth is
`RingHom.Smooth`, the source's Definition 00T2."]
public theorem _root_.RingHom.Smooth.exists_baseChange_smooth_of_colimitPresentation
    {R : Type u} [CommRing R] {J : Type w} [Category.{t} J] [IsFiltered J]
    {A : CommAlgCat.{v} R} (pres : ColimitPresentation J A)
    [PreservesColimit (pres.diag ⋙ forget₂ (CommAlgCat.{v} R) CommRingCat.{v})
      (forget CommRingCat)]
    {B C : Type*} [CommRing B] [CommRing C] [Algebra R B] [Algebra R C] (φ : B →ₐ[R] C)
    (hφ : φ.toRingHom.FinitePresentation)
    (hA : (Algebra.TensorProduct.map (AlgHom.id R ↥A) φ).toRingHom.Smooth) :
    ∃ i : J, (Algebra.TensorProduct.map (AlgHom.id R ↥(pres.diag.obj i)) φ).toRingHom.Smooth := by
  obtain ⟨i, hi⟩ := exists_formallySmooth pres φ hφ (RingHom.smooth_def.mp hA).1
  exact ⟨i, RingHom.smooth_def.mpr ⟨hi, finitePresentation_baseChange _ φ hφ⟩⟩

end DCAG.SpreadingOut.Smoothness

open CategoryTheory Limits

namespace RingHom.Smooth

end RingHom.Smooth

end

@[expose] public section

open CategoryTheory Limits
open scoped TensorProduct

universe u

/-! ### Decomposition of the argument

The Stacks 0CAQ argument is realised by the lemmas below:

```
  smooth  A → B   (A = colim_i A_i)
    │  (1) descend the *smooth* algebra to a finitely-generated subalgebra
    │      A₀ ⊆ A  of finite type over ℤ   [Stacks 00TP]
    ▼
  smooth  A₀ → B₀   with   B ≅ A ⊗_{A₀} B₀
    │  (2) the finite-type inclusion ι₀ : A₀ → A = colim A_i factors through
    │      a finite stage A_i = F.obj i        [Stacks 10.127.3 / 10.138.14]
    ▼
  ring map  φ : A₀ → A_i   with   ψ_i ∘ φ = ι₀
    │  (3) set  B_i := A_i ⊗_{A₀} B₀  (base change of the smooth A₀-algebra B₀
    │      along φ); base change preserves smoothness            [00TP/baseChange]
    ▼
  smooth  A_i → B_i   and   B ≅ A ⊗_{A₀} B₀ ≅ A ⊗_{A_i} (A_i ⊗_{A₀} B₀)
                               = A ⊗_{A_i} B_i ≅ B_i ⊗_{A_i} A
```

The last step uses `Algebra.TensorProduct.cancelBaseChange` and
`Algebra.TensorProduct.comm`.
-/

end
