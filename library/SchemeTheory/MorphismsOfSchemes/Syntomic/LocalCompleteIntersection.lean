/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Syntomic/LocalCompleteIntersection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Sober.Defs
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Defs
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.LocalRing
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldExtension
public import Preliminaries.CommutativeAlgebra.Syntomic.BaseChange
public import Preliminaries.CommutativeAlgebra.Smooth.Syntomic
public import Preliminaries.CommutativeAlgebra.Syntomic.Morphisms

/-!
# Local complete intersections over a field

* `AlgebraicGeometry.localCompleteIntersection_tfae`: a scheme locally of finite type over a field
  is a local complete intersection if and only if it has affine neighbourhoods that are global
  complete intersections, and if and only if its local rings are complete intersections.

## References

* [Stacks Project, Tag 01UG](https://stacks.math.columbia.edu/tag/01UG)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CommRingCat

universe u

namespace AlgebraicGeometry

section Aux

universe w v

/-- An algebra over a field is syntomic if and only if it is a local complete intersection. -/
private theorem syntomic_iff_lci_over_field (k : Type w) [Field k] (A : Type v)
    [CommRing A] [Algebra k A] :
    Algebra.Syntomic k A ↔ _root_.IsLocalCompleteIntersection k A := by
  let : Algebra A ((⊥ : Ideal k).Fiber A) := Algebra.TensorProduct.rightAlgebra
  have : Algebra.IsPushout k (⊥ : Ideal k).ResidueField A ((⊥ : Ideal k).Fiber A) :=
    inferInstance
  have key := Algebra.IsPushout.isLocalCompleteIntersection_iff k (⊥ : Ideal k).ResidueField A
    ((⊥ : Ideal k).Fiber A)
  refine ⟨fun h => ?_, fun ⟨s, hs, hg⟩ => ?_⟩
  · exact key.mp (h.isLocalCompleteIntersection_fiber ⊥)
  · have : Algebra.FiniteType k A :=
      Algebra.FiniteType.of_span_eq_top_target s hs (fun g hgs => (hg g hgs).finiteType)
    refine
      { flat := inferInstance
        finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance
        isLocalCompleteIntersection_fiber := fun p hp => ?_ }
    obtain rfl : p = ⊥ := Ideal.eq_bot_of_prime p
    exact key.mpr ⟨s, hs, hg⟩

/-- For an isomorphism of fields `k ≅ K`, a `K`-algebra is syntomic over `K` if and only if it is a
local complete intersection over `k`. -/
private theorem syntomic_iff_lci_of_fieldEquiv {k K : Type w} [Field k] [Field K]
    [Algebra k K] (hbij : Function.Bijective (algebraMap k K)) (A : Type v) [CommRing A]
    [Algebra k A] [Algebra K A] [IsScalarTower k K A] :
    Algebra.Syntomic K A ↔ _root_.IsLocalCompleteIntersection k A := by
  have hff : (algebraMap k K).FaithfullyFlat := RingHom.FaithfullyFlat.of_bijective hbij
  have : Module.FaithfullyFlat k K :=
    (RingHom.faithfullyFlat_algebraMap_iff (R := k) (S := K)).mp hff
  have : Algebra.IsPushout k K A A :=
    (Algebra.IsPushout.of_bijective_left (T := A) (A := K) hbij).symm
  exact (Algebra.IsPushout.syntomic_iff k K A A).trans (syntomic_iff_lci_over_field k A)

end Aux

/-- A field is the ring of global sections of its spectrum. -/
private lemma bijective_algebraMap_specGlobalSections (k : Type u) [Field k] :
    Function.Bijective
      (CommRingCat.ofHom (RingHom.id k) ≫ (Scheme.ΓSpecIso (.of k)).inv).hom := by
  have hinv := ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv
  change Function.Bijective (((Scheme.ΓSpecIso (.of k)).inv).hom.comp (RingHom.id k))
  exact hinv.comp Function.bijective_id

/-- For an open `U` of a scheme over a field `k`, the ring `Γ(X, U)` is syntomic over the global
sections of `Spec k` if and only if it is a local complete intersection over `k`. -/
private theorem syntomic_sections_iff_isLocalCompleteIntersection
    (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) (U : X.Opens)
    (hU : U ≤ f ⁻¹ᵁ (⊤ : (Spec (.of k)).Opens))
    [Algebra Γ(Spec (.of k), ⊤) Γ(X, U)] [Algebra k Γ(X, U)]
    (hK : algebraMap Γ(Spec (.of k), ⊤) Γ(X, U) = (f.appLE ⊤ U hU).hom)
    (hk : algebraMap k Γ(X, U) =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U hU).hom) :
    Algebra.Syntomic Γ(Spec (.of k), ⊤) Γ(X, U) ↔
      _root_.IsLocalCompleteIntersection k Γ(X, U) := by
  let K : Type u := Γ(Spec (.of k), ⊤)
  let eK := CommRingCat.ofHom (RingHom.id k) ≫ (Scheme.ΓSpecIso (.of k)).inv
  have hKfield : IsField K :=
    (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.toMulEquiv.isField
      (Field.toIsField k)
  let : Field K := hKfield.toField
  let : Algebra k K := eK.hom.toAlgebra
  have : IsScalarTower k K Γ(X, U) := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    rw [hk, hK]
    change ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U hU).hom a =
      (f.appLE ⊤ U hU).hom (eK.hom a)
    exact CommRingCat.comp_apply (Scheme.ΓSpecIso (.of k)).inv _ a
  have hbij : Function.Bijective (algebraMap k K) :=
    bijective_algebraMap_specGlobalSections k
  exact syntomic_iff_lci_of_fieldEquiv (k := k) (K := K) hbij Γ(X, U)

/-- The structures of `k`-algebra on `Γ(X, U)` and on the local ring at a point of `U` are
compatible. -/
private theorem isScalarTower_sections_stalk (k : Type u) [Field k] (X : Scheme.{u})
    (f : X ⟶ Spec (.of k)) (U : X.Opens) (x : X) (hx : x ∈ U)
    [Algebra k Γ(X, U)] [Algebra k (X.presheaf.stalk x)] [Algebra Γ(X, U) (X.presheaf.stalk x)]
    (hk : algebraMap k Γ(X, U) = ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U (by simp)).hom)
    (hs : algebraMap k (X.presheaf.stalk x) = ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫
      X.presheaf.germ ⊤ x (by simp)).hom)
    (hg : algebraMap Γ(X, U) (X.presheaf.stalk x) = (X.presheaf.germ U x hx).hom) :
    IsScalarTower k Γ(X, U) (X.presheaf.stalk x) := by
  apply IsScalarTower.of_algebraMap_eq
  intro a
  rw [hs, hg, hk]
  change (X.presheaf.germ ⊤ x (by simp))
      (((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom a) =
    (X.presheaf.germ U x hx)
      ((f.appTop ≫ X.presheaf.map (homOfLE le_top).op)
        (((Scheme.ΓSpecIso (.of k)).inv).hom a))
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
  rw [← X.presheaf.germ_res_apply (homOfLE le_top) x hx]

/-- The local rings of a local complete intersection over a field are complete intersections. -/
private theorem stalk_completeIntersection_of_lci (k : Type u) [Field k] (X : Scheme.{u})
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (U : X.affineOpens) (x : X)
    (hx : x ∈ U.1) :
    letI : Algebra k Γ(X, U.1) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U.1 (by simp)).hom.toAlgebra
    letI : Algebra k (X.presheaf.stalk x) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫
        X.presheaf.germ ⊤ x (by simp)).hom.toAlgebra
    _root_.IsLocalCompleteIntersection k Γ(X, U.1) →
      IsCompleteIntersection k (X.presheaf.stalk x) := by
  let : Algebra k Γ(X, U.1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U.1 (by simp)).hom.toAlgebra
  let : Algebra k (X.presheaf.stalk x) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫
      X.presheaf.germ ⊤ x (by simp)).hom.toAlgebra
  intro h
  let : Algebra Γ(X, U.1) (X.presheaf.stalk x) :=
    (X.presheaf.germ U.1 x hx).hom.toAlgebra
  have := isScalarTower_sections_stalk k X f U.1 x hx
    (RingHom.algebraMap_toAlgebra _) (RingHom.algebraMap_toAlgebra _)
    (RingHom.algebraMap_toAlgebra _)
  let q : Ideal Γ(X, U.1) := (U.2.primeIdealOf ⟨x, hx⟩).asIdeal
  have : q.IsPrime := (U.2.primeIdealOf ⟨x, hx⟩).isPrime
  have : IsLocalization.AtPrime (X.presheaf.stalk x) q := U.2.isLocalization_stalk ⟨x, hx⟩
  have : Algebra.FiniteType k Γ(X, U.1) := by
    obtain ⟨s, hs, hg⟩ := h
    exact Algebra.FiniteType.of_span_eq_top_target s hs (fun g hgs => (hg g hgs).finiteType)
  have hci := ((_root_.IsLocalCompleteIntersection.tfae k Γ(X, U.1)).out 1 2).mp h
  exact hci q (X.presheaf.stalk x)

/-- A nonempty open subset of the spectrum of a field is the whole spectrum. -/
private lemma eq_top_of_mem_spec_field (k : Type u) [Field k] {V : (Spec (.of k)).Opens}
    {y : Spec (.of k)} (hy : y ∈ V) : V = ⊤ :=
  have : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  top_unique fun z _ ↦ Subsingleton.elim y z ▸ hy

/-- The local rings of a local complete intersection over a field are complete intersections. -/
private theorem isCompleteIntersection_stalk (k : Type u) [Field k] (X : Scheme.{u})
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (hf : IsLocalCompleteIntersectionOverField f)
    (x : X) :
    letI : Algebra k (X.presheaf.stalk x) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ x (by simp)).hom.toAlgebra
    IsCompleteIntersection k (X.presheaf.stalk x) := by
  obtain ⟨U, hxU, V, hUV, hsyn⟩ := (syntomicAt_iff f x).mp (hf x)
  obtain rfl : V = ⟨(⊤ : (Spec (.of k)).Opens), isAffineOpen_top _⟩ :=
    Subtype.ext (eq_top_of_mem_spec_field k (hUV hxU))
  let : Algebra Γ(Spec (.of k), ⊤) Γ(X, U.1) := (f.appLE ⊤ U.1 (by simp)).hom.toAlgebra
  let : Algebra k Γ(X, U.1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U.1 (by simp)).hom.toAlgebra
  exact stalk_completeIntersection_of_lci k X f U x hxU
    ((syntomic_sections_iff_isLocalCompleteIntersection k X f U.1 (by simp)
      (RingHom.algebraMap_toAlgebra _) (RingHom.algebraMap_toAlgebra _)).mp hsyn)

/-- The ring of an affine open of a scheme locally of finite type over a field `k` is a `k`-algebra
of finite type. -/
private lemma finiteType_sections (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] (U : X.affineOpens) :
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U.1 (by simp)).hom.FiniteType :=
  (f.finiteType_appLE (isAffineOpen_top _) U.2 (by simp)).comp
    (.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2)

/-- For an affine open `U` of a scheme over a field `k`, the `k`-algebra `Γ(X, D(g))` is the
localization of `Γ(X, U)` away from `g`. -/
private lemma nonempty_localizationAway_algEquiv (k : Type u) [Field k] (X : Scheme.{u})
    (f : X ⟶ Spec (.of k)) (U : X.affineOpens) (g : Γ(X, U.1)) :
    letI : Algebra k Γ(X, U.1) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U.1 (by simp)).hom.toAlgebra
    letI : Algebra k Γ(X, X.basicOpen g) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ (X.basicOpen g) (by simp)).hom.toAlgebra
    Nonempty (Localization.Away g ≃ₐ[k] Γ(X, X.basicOpen g)) := by
  let : Algebra k Γ(X, U.1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U.1 (by simp)).hom.toAlgebra
  let : Algebra k Γ(X, X.basicOpen g) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ (X.basicOpen g) (by simp)).hom.toAlgebra
  let : Algebra Γ(X, U.1) Γ(X, X.basicOpen g) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom.toAlgebra
  have hcomp : ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U.1 (by simp)) ≫
      X.presheaf.map (homOfLE (X.basicOpen_le g)).op =
        (Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ (X.basicOpen g) (by simp) := by
    rw [Category.assoc, f.appLE_map (by simp) (homOfLE (X.basicOpen_le g)).op]
  have : IsScalarTower k Γ(X, U.1) Γ(X, X.basicOpen g) :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom hcomp).symm
  have : IsLocalization.Away g Γ(X, X.basicOpen g) := U.2.isLocalization_basicOpen g
  exact ⟨(IsLocalization.algEquiv (.powers g) (Localization.Away g)
    Γ(X, X.basicOpen g)).restrictScalars k⟩

/-- A point of a scheme locally of finite type over a field whose local ring is a complete
intersection has an affine open neighbourhood whose ring is a global complete intersection. -/
private theorem exists_affine_isGlobalCompleteIntersection (k : Type u) [Field k] (X : Scheme.{u})
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : X)
    (h : letI : Algebra k (X.presheaf.stalk x) :=
        ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ x (by simp)).hom.toAlgebra
      IsCompleteIntersection k (X.presheaf.stalk x)) :
    ∃ U : X.affineOpens, x ∈ U.1 ∧
      letI : Algebra k Γ(X, U.1) :=
        ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U.1 (by simp)).hom.toAlgebra
      IsGlobalCompleteIntersection k Γ(X, U.1) := by
  obtain ⟨_, ⟨U₀, hU₀, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let U : X.affineOpens := ⟨U₀, hU₀⟩
  let : Algebra k Γ(X, U.1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U.1 (by simp)).hom.toAlgebra
  let : Algebra k (X.presheaf.stalk x) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫
      X.presheaf.germ ⊤ x (by simp)).hom.toAlgebra
  let : Algebra Γ(X, U.1) (X.presheaf.stalk x) :=
    (X.presheaf.germ U.1 x hxU).hom.toAlgebra
  have := isScalarTower_sections_stalk k X f U.1 x hxU
    (RingHom.algebraMap_toAlgebra _) (RingHom.algebraMap_toAlgebra _)
    (RingHom.algebraMap_toAlgebra _)
  let q : Ideal Γ(X, U.1) := (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal
  have : q.IsPrime := (U.2.primeIdealOf ⟨x, hxU⟩).isPrime
  have : IsLocalization.AtPrime (X.presheaf.stalk x) q := U.2.isLocalization_stalk ⟨x, hxU⟩
  have : Algebra.FiniteType k Γ(X, U.1) := finiteType_sections k X f U
  have htfae := (IsCompleteIntersection.localization_atPrime_tfae.{u, u, u, u} k Γ(X, U.1) q
    (X.presheaf.stalk x)).out 1 3
  obtain ⟨g, hgq, hgci⟩ := htfae.mp h
  obtain ⟨e⟩ := nonempty_localizationAway_algEquiv k X f U g
  let : Algebra k Γ(X, X.basicOpen g) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ (X.basicOpen g) (by simp)).hom.toAlgebra
  refine ⟨⟨X.basicOpen g, U.2.basicOpen g⟩, ?_, gci_transport k e hgci⟩
  change x ∈ X.basicOpen g
  rw [← U.2.fromSpec_image_basicOpen]
  exact ⟨U.2.primeIdealOf ⟨x, hxU⟩, (PrimeSpectrum.mem_basicOpen g _).2 hgq,
    U.2.fromSpec_primeIdealOf ⟨x, hxU⟩⟩

/-- **Stacks 01UG.** For a scheme locally of finite type over a field, the following are equivalent:
it is a local complete intersection; every point has an affine open neighbourhood whose ring is a
global complete intersection; every local ring is a complete intersection over the field. -/
@[stacks 01UG]
theorem localCompleteIntersection_tfae (k : Type u) [Field k]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    let globalCI := fun U : X.Opens ↦
      letI : Algebra k Γ(X, U) :=
        ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U (by simp)).hom.toAlgebra
      IsGlobalCompleteIntersection k Γ(X, U)
    let localCI := fun x : X ↦
      letI : Algebra k (X.presheaf.stalk x) :=
        ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫
          X.presheaf.germ ⊤ x (by simp)).hom.toAlgebra
      IsCompleteIntersection k (X.presheaf.stalk x)
    List.TFAE [
      IsLocalCompleteIntersectionOverField f,
      ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ globalCI U.1,
      ∀ x : X, localCI x] := by
  tfae_have 1 → 3 := isCompleteIntersection_stalk k X f
  tfae_have 3 → 2 := fun h x ↦ exists_affine_isGlobalCompleteIntersection k X f x (h x)
  tfae_have 2 → 1 := by
    intro h x
    obtain ⟨U, hxU, hgci⟩ := h x
    let : Algebra Γ(Spec (.of k), ⊤) Γ(X, U.1) := (f.appLE ⊤ U.1 (by simp)).hom.toAlgebra
    let : Algebra k Γ(X, U.1) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U.1 (by simp)).hom.toAlgebra
    exact (syntomicAt_iff f x).mpr ⟨U, hxU, ⟨⊤, isAffineOpen_top _⟩, by simp,
      (syntomic_sections_iff_isLocalCompleteIntersection k X f U.1 (by simp)
        (RingHom.algebraMap_toAlgebra _) (RingHom.algebraMap_toAlgebra _)).mpr
        hgci.isLocalCompleteIntersection⟩
  tfae_finish

end AlgebraicGeometry
