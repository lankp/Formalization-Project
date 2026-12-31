/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/InvertibleFunctions/ConnectedReducedBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme
public import SchemeTheory.Varieties.Defs.GlobalSections
public import SchemeTheory.Varieties.Geometric.ComponentsOverFiniteSeparableExtension
public import SchemeTheory.Varieties.Geometric.IrreducibleComponentsBaseChange
public import SchemeTheory.Varieties.GeometricIrreducibleComponents.OrbitDecomposition
public import SchemeTheory.Varieties.Geometrically.IrreducibleSeparablyClosed
public import SchemeTheory.Varieties.InvertibleFunctions.FiniteType

/-!
# Invertible functions on a connected reduced scheme over a field

Let `X` be a connected reduced scheme, locally of finite type over a field `k`, with finitely many
irreducible components.  If `k` is integrally closed in the ring of global functions, then the group
of invertible global functions on `X` modulo `k^*` is finitely generated.

## Main results

* `AlgebraicGeometry.fg_units_quotient_of_integrallyClosed`

## References

* [Stacks Project, Tag 04L7](https://stacks.math.columbia.edu/tag/04L7)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-! ### Units of a subring of a finite product -/

section Units

variable {k K A : Type*} [Field k] [Field K] [Algebra k K] [Algebra.IsAlgebraic k K] [CommRing A]
  {ι : Type*} [Finite ι] {B : ι → Type*} [∀ i, CommRing (B i)] (φ : k →+* A) (ρ : ∀ i, A →+* B i)
  (φ' : ∀ i, K →+* B i)

/-- Let `A` be a `k`-algebra that embeds in a finite product of algebras `B i` over an algebraic
extension `K` of `k`.  An element of `A` whose image in every `B i` comes from `K` is integral
over `k`. -/
private theorem isIntegralElem_of_forall_mem_range
    (hcomm : ∀ i, (ρ i).comp φ = (φ' i).comp (algebraMap k K))
    (hinj : ∀ a, (∀ i, ρ i a = 0) → a = 0) {a : A} (ha : ∀ i, ρ i a ∈ (φ' i).range) :
    φ.IsIntegralElem a := by
  have := Fintype.ofFinite ι
  choose b hb using ha
  refine ⟨∏ i, minpoly k (b i), Polynomial.monic_prod_of_monic _ _ fun i _ ↦
    minpoly.monic (Algebra.IsAlgebraic.isAlgebraic (b i)).isIntegral, hinj _ fun i ↦ ?_⟩
  rw [Polynomial.hom_eval₂, hcomm, ← hb, ← Polynomial.hom_eval₂, Polynomial.eval₂_finsetProd,
    Finset.prod_eq_zero (Finset.mem_univ i), map_zero]
  rw [← Polynomial.aeval_def, minpoly.aeval]

/-- Let `A` be a `k`-algebra in which `k` is integrally closed, and let `A` embed in a finite
product of algebras `B i` over an algebraic extension `K` of `k`.  If the units of every `B i`
modulo `K^*` form a finitely generated group, then so do the units of `A` modulo `k^*`. -/
private theorem fg_units_quotient_of_forall_fg
    (hcomm : ∀ i, (ρ i).comp φ = (φ' i).comp (algebraMap k K))
    (hinj : ∀ a, (∀ i, ρ i a = 0) → a = 0) (hint : ∀ a, φ.IsIntegralElem a → a ∈ Set.range φ)
    (hfg : ∀ i, Group.FG ((B i)ˣ ⧸ (Units.map (φ' i).toMonoidHom).range)) :
    Group.FG (Aˣ ⧸ (Units.map φ.toMonoidHom).range) := by
  have : Group.FG (∀ i, (B i)ˣ ⧸ (Units.map (φ' i).toMonoidHom).range) := by
    rw [Group.fg_def, ← Subgroup.pi_top]
    exact Subgroup.FG.pi fun i ↦ Group.fg_def.mp (hfg i)
  refine Group.fg_quotient_of_ker_eq (MonoidHom.pi fun i ↦
    (QuotientGroup.mk' (Units.map (φ' i).toMonoidHom).range).comp (Units.map (ρ i).toMonoidHom))
    (le_antisymm (fun u hu ↦ ?_) ?_)
  · obtain ⟨c, hc⟩ := hint u (isIntegralElem_of_forall_mem_range φ ρ φ' hcomm hinj fun i ↦ by
      obtain ⟨b, hb⟩ := (QuotientGroup.eq_one_iff _).mp (congrFun hu i)
      exact ⟨b, congrArg Units.val hb⟩)
    obtain rfl | hc0 := eq_or_ne c 0
    · have : Subsingleton A := subsingleton_of_zero_eq_one
        (isUnit_zero_iff.mp ((hc.symm.trans (map_zero φ)) ▸ u.isUnit))
      exact ⟨1, Units.ext (Subsingleton.elim _ _)⟩
    · exact ⟨Units.mk0 c hc0, Units.ext hc⟩
  · rintro _ ⟨c, rfl⟩
    exact funext fun i ↦ (QuotientGroup.eq_one_iff _).mpr
      ⟨Units.map (algebraMap k K).toMonoidHom c, Units.ext (DFunLike.congr_fun (hcomm i) c.1).symm⟩

end Units

/-! ### The irreducible components of the base change to an algebraic closure -/

/-- A global section of a reduced scheme that pulls back to zero along every member of a jointly
surjective family of morphisms is zero. -/
private theorem eq_zero_of_appTop_eq_zero_of_jointly_surjective {X : Scheme.{u}} [IsReduced X]
    {ι : Type*} {Y : ι → Scheme.{u}} (r : ∀ i, Y i ⟶ X)
    (hcover : ∀ x : X, ∃ i y, (r i) y = x) (s : Γ(X, ⊤))
    (hs : ∀ i, (r i).appTop.hom s = 0) : s = 0 := by
  refine (basicOpen_eq_bot_iff s).mp (le_antisymm ?_ bot_le)
  intro x hx
  obtain ⟨i, y, rfl⟩ := hcover x
  have hy : y ∈ (Y i).basicOpen ((r i).appTop s) := by
    rw [← Scheme.Hom.preimage_basicOpen_top]
    exact hx
  rw [hs i, Scheme.basicOpen_zero] at hy
  exact hy.elim

/-- If a scheme locally of finite type over a field `k` has finitely many irreducible components,
then so has its base change to an algebraic closure of `k`. -/
@[ega "IV 4.4.1" "special case"]
private theorem finite_irreducibleComponents_baseChange_algebraicClosure
    (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] (hX : (irreducibleComponents (X : Type u)).Finite) :
    (irreducibleComponents (pullback (C := Scheme.{u}) f
      (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))))).Finite := by
  let Kₛ := SeparableClosure k
  let K := AlgebraicClosure k
  let e := baseChangeTowerIsoTo f _ _ _ (specMap_algebraMap_comp k Kₛ K).symm
  have hbij := bijOn_irreducibleComponents_baseChange_of_isSepClosed Kₛ K _
    (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k Kₛ))))
  have hfin := (finite_irreducibleComponents_baseChange_of_isSepClosure k Kₛ X f hX).of_injOn
    hbij.mapsTo hbij.injOn
  refine (hfin.image (e.hom.base '' ·)).subset fun Z hZ ↦
    ⟨_, preimage_mem_irreducibleComponents_of_iso e hZ, ?_⟩
  exact Set.image_preimage_eq Z e.hom.homeomorph.surjective

/-- For an irreducible component of a scheme locally of finite type over an algebraically closed
field `K`, with its reduced structure, the group of invertible functions modulo `K^*` is finitely
generated. -/
private theorem fg_units_quotient_reducedComponent (K : Type u) [Field K] [IsAlgClosed K]
    {Z : Scheme.{u}} (g : Z ⟶ Spec (.of K)) [LocallyOfFiniteType g] (C : TopologicalSpace.Closeds Z)
    (hC : (C : Set Z) ∈ irreducibleComponents Z) :
    Group.FG (Γ((Scheme.IdealSheafData.vanishingIdeal C).subscheme, ⊤)ˣ ⧸
      (Units.map (((Scheme.ΓSpecIso (.of K)).inv ≫
        ((Scheme.IdealSheafData.vanishingIdeal C).subschemeι ≫
          g).appTop).hom).toMonoidHom).range) :=
  have : IrreducibleSpace (Scheme.IdealSheafData.vanishingIdeal C).subscheme :=
    Scheme.IdealSheafData.irreducibleSpace_subscheme Z _
      (by rw [Scheme.IdealSheafData.range_subschemeι_vanishingIdeal]; exact hC.1)
  have := isIntegral_of_irreducibleSpace_of_isReduced
    (Scheme.IdealSheafData.vanishingIdeal C).subscheme
  fg_units_quotient_of_locallyOfFiniteType K _

/-- For a commutative square formed by morphisms `Y ⟶ X`, `X ⟶ Spec k`, `Y ⟶ Spec K` and the
morphism `Spec K ⟶ Spec k` given by a homomorphism `k → K`, the square of rings of global sections
is commutative. -/
private theorem appTop_comp_eq_of_comp_eq {k K : CommRingCat.{u}} {X Y : Scheme.{u}} {r : Y ⟶ X}
    {f : X ⟶ Spec k} {g : Y ⟶ Spec K} {α : k ⟶ K} (h : r ≫ f = g ≫ Spec.map α) :
    r.appTop.hom.comp ((Scheme.ΓSpecIso k).inv ≫ f.appTop).hom =
      ((Scheme.ΓSpecIso K).inv ≫ g.appTop).hom.comp α.hom := by
  rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp, Category.assoc, ← Scheme.Hom.comp_appTop, h,
    Scheme.Hom.comp_appTop, Scheme.ΓSpecIso_inv_naturality_assoc]

/-- **Stacks Project, Tag 04L7 (1).** Let `X` be a connected reduced scheme, locally of finite type
over a field `k`, with finitely many irreducible components.  If every global function on `X` that
is integral over `k` is a constant from `k`, then the group of invertible global functions on `X`
modulo `k^*` is finitely generated. -/
@[stacks 04L7 "integral_closure_of_ground_field_is_ground_field"]
theorem fg_units_quotient_of_integrallyClosed (k : Type u) [Field k] (X : Scheme.{u})
    (f : X ⟶ Spec (.of k)) [ConnectedSpace X] [IsReduced X] [LocallyOfFiniteType f]
    (hX : (irreducibleComponents (X : Type u)).Finite)
    (h1 : ∀ a : Γ(X, ⊤), (((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom).IsIntegralElem a →
      a ∈ Set.range ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom) :
    Group.FG (Γ(X, ⊤)ˣ ⧸ (Units.map
      (((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom).toMonoidHom).range) := by
  let K := AlgebraicClosure k
  let q := pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))
  let g := pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K)))
  let P : Scheme.{u} := pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))
  let ι := irreducibleComponents P
  have : Finite ι := finite_irreducibleComponents_baseChange_algebraicClosure k X f hX
  let C (i : ι) : TopologicalSpace.Closeds P :=
    ⟨i.1, isClosed_of_mem_irreducibleComponents i.1 i.2⟩
  let c (i : ι) := (Scheme.IdealSheafData.vanishingIdeal (C i)).subschemeι
  have hcover (x : X) : ∃ i y, (c i ≫ q) y = x := by
    have hq : Function.Surjective q := q.surjective
    obtain ⟨z, rfl⟩ := hq x
    obtain ⟨y, hy⟩ : z ∈ Set.range (c ⟨irreducibleComponent z,
        irreducibleComponent_mem_irreducibleComponents z⟩) :=
      (Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _).symm ▸ mem_irreducibleComponent
    exact ⟨_, y, congrArg q hy⟩
  have hcomm (i : ι) : (c i ≫ q) ≫ f =
      (c i ≫ g) ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
    rw [Category.assoc, Category.assoc]
    exact congrArg (c i ≫ ·) pullback.condition
  exact fg_units_quotient_of_forall_fg (K := K) _ (fun i ↦ (c i ≫ q).appTop.hom)
    (fun i ↦ ((Scheme.ΓSpecIso (.of K)).inv ≫ (c i ≫ g).appTop).hom)
    (fun i ↦ appTop_comp_eq_of_comp_eq (hcomm i))
    (eq_zero_of_appTop_eq_zero_of_jointly_surjective _ hcover) h1
    fun i ↦ fg_units_quotient_reducedComponent K g (C i) i.2

end AlgebraicGeometry

end
