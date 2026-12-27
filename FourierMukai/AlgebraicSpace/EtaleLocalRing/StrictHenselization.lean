/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.EtaleLocalRing.Defs
public import FourierMukai.AlgebraicSpace.OverRat.Defs
public import StacksFrontier.AlgebraicGeometry.Spaces.SectionsOfPullback
import FourierMukai.AlgebraicSpace.OverRat.Basic
import FourierMukai.ForStacks.RingTheory.Henselian.CompletionStrictHenselization
import StacksFrontier.AlgebraicGeometry.Spaces.Decent.EtaleLocalRingChartHenselization
import StacksFrontier.AlgebraicGeometry.Variety.DeltaInvariant.Henselization

/-!
# The étale local ring is a strict henselization

Let `X` be an algebraic space, `a : U ⟶ X` an étale morphism from a scheme, `u` a point of `U` and
`x` a geometric point of `X` lying over the image of `u`.  The étale local ring `𝒪_{X,x}`,
AxiomMath's `AlgebraicGeometry.Space.etaleLocalRing`, is a strict henselization of `𝒪_{U,u}`
([Stacks, Tag 04KF]).  If `X` is Noetherian, it follows that `𝒪_{X,x}` is a Noetherian local ring
of the dimension of `𝒪_{U,u}`.

## Main results

* `FourierMukai.AlgebraicSpace.exists_isHenselization_etaleLocalRing`: the strict henselization.
* `FourierMukai.AlgebraicSpace.isNoetherianRing_and_ringKrullDim_etaleLocalRing`: the dimension and
  the residue field.
* `FourierMukai.AlgebraicSpace.isAlgClosed_of_isOverRat`: the case of a space over `ℚ`.
* `FourierMukai.AlgebraicSpace.exists_isHenselization_etaleLocalRing_of_isIso`: the case of a
  scheme.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 2.18 (1).
* [Stacks Project](https://stacks.math.columbia.edu), Tags 04KF, 05VN, 06LK and 08AH.

## Tags

étale local ring, strict henselization, geometric point
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space IsLocalRing

universe u v

namespace FourierMukai.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}
  {U : BigFppfOver B S hS} {a : Space.yonedaSpace B S hS U ⟶ X} (ha : Space.IsEtale B S hS a.hom)
  {u : (BigFppfOver.toScheme B S hS).obj U} (x : GeometricPoint B S hS X.1)
  (hu : ptsMap a ((pointsEquivScheme B S hS U).symm u) = x.image)
  (k : Type v) [Field k]
  [algk : Algebra (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k]
  [sepk : IsSepClosure (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k]

include ha hu in
/-- A geometric point `x` over the image of a point `u` of an étale chart `a : U ⟶ X` lifts to a
geometric point of `U` over `u`. -/
theorem exists_hom_app_eq_and_map_closedPoint_eq : ∃ p : x.val.siteObject ⟶ U,
    a.hom.app (.op x.val.siteObject) p = x.val.value ∧
      (BigFppfOver.toScheme B S hS).map p (closedPoint x.val.carrier) = u := by
  obtain ⟨xU, hxu, hxU⟩ := exists_geometricPoint_lift_of_isEtale B S hS
    (Space.yonedaSpace B S hS U).2 X.2 a.hom ha x _ hu
  obtain ⟨x, hx⟩ := x
  obtain rfl : FieldValuedPoint.map B S hS _ a.hom xU.val = x := hxU
  exact ⟨xU.val.value, rfl, (pointsToScheme_class_eq B S hS U xU.val _).symm.trans
    ((pointsEquivScheme B S hS U).symm_apply_eq.1 hxu.symm).symm⟩

/-- Every canonical homomorphism `𝒪_{U,u} ⟶ 𝒪_{X,x}` is a strict henselization, with residue field
every separable closure `k` of `κ(u)`. -/
theorem IsCanonicalStalkHom.isHenselization {ha : Space.IsEtale B S hS a.hom}
    {x : GeometricPoint B S hS X.1} {φ : ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u →+*
      etaleLocalRing B S hS X.1 x} (h : IsCanonicalStalkHom ha x φ) :
    letI := φ.toAlgebra
    IsHenselization (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) k
      (etaleLocalRing B S hS X.1 x) := by
  obtain ⟨p, hp, rfl, hφ⟩ := h
  let V := etaleNeighborhood ha p hp
  let R := chartLocalRing B S hS X.1 V
  obtain rfl : φ = chartLocalRingToEtaleLocalRing B S hS X.1 X.2 V := by
    refine RingHom.ext fun z ↦ ?_
    obtain ⟨W, hW, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (chartScheme V.chart).presheaf z
    exact (hφ W hW hW s).trans (chartLocalRingToEtaleLocalRing_germ_open B S hS X.2 V W hW s).symm
  let := (chartLocalRingToEtaleLocalRing B S hS X.1 X.2 V).toAlgebra
  have := isHenselization_chartLocalRingToEtaleLocalRing B S hS X.1 X.2 V
  let κ := separableClosure (ResidueField R) (chartGeometricPoint V).residueField
  have key (l : Type v) [Field l] [Algebra (ResidueField R) l] [IsSepClosure (ResidueField R) l] :
      IsHenselization R l (etaleLocalRing B S hS X.1 x) :=
    IsHenselization.of_algEquiv (L := κ) (IsSepClosure.equiv (ResidueField R) l κ)
  exact @key k _ algk sepk

include ha hu in
/-- **Lemma 2.18** (`lem:preliminaries-etale-local-ring`), (1), the first assertion: let `a : U ⟶ X`
be an étale morphism from a scheme to an algebraic space, `u` a point of `U`, and `x` a geometric
point of `X` over the image of `u`. For every separable closure `k` of `κ(u)`, the étale local ring
`𝒪_{X,x}` is a strict henselization of `𝒪_{U,u}` with residue field `k`, by the canonical
homomorphism, which sends the germ of a section of `𝒪_U` to its germ at `x`.

Source statement: "There exists an isomorphism
$\mathcal{O}_{X,\overline{x}} \cong \mathcal{O}_{U,u}^{\textrm{sh}}$. Here the strict Henselization
is taken with respect to a separable closure $k$ of $\kappa(u)$." -/
@[paper Lan26m "lem:preliminaries-etale-local-ring-sh" "(henselization)"]
theorem exists_isHenselization_etaleLocalRing :
    ∃ φ : ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u →+*
        etaleLocalRing B S hS X.1 x,
      letI := φ.toAlgebra
      IsCanonicalStalkHom ha x φ ∧
        IsHenselization (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) k
          (etaleLocalRing B S hS X.1 x) := by
  obtain ⟨p, hp, rfl⟩ := exists_hom_app_eq_and_map_closedPoint_eq ha x hu
  let V := etaleNeighborhood ha p hp
  have h : IsCanonicalStalkHom ha x (chartLocalRingToEtaleLocalRing B S hS X.1 X.2 V) :=
    ⟨p, hp, rfl, fun W _ hW s ↦ chartLocalRingToEtaleLocalRing_germ_open B S hS X.2 V W hW s⟩
  exact ⟨_, h, h.isHenselization k (algk := algk) (sepk := sepk)⟩

include ha hu in
/-- **Lemma 2.18** (`lem:preliminaries-etale-local-ring`), (1), the second assertion: in the
situation of `exists_isHenselization_etaleLocalRing`, if `X` is Noetherian, then `𝒪_{X,x}` is a
Noetherian local ring (`instIsLocalRingEtaleLocalRing`) of the dimension of `𝒪_{U,u}`, and its
residue field is isomorphic to `k` over `κ(u)`.  This is Lemma 2.17 (1), that is, Stacks Tags 06LJ
and 06LK.

Source statement: "In particular, $\mathcal{O}_{X,\overline{x}}$ is a Noetherian local ring of
dimension $\dim \mathcal{O}_{U,u}$, and its residue field is isomorphic to $k$." -/
@[paper Lan26m "lem:preliminaries-etale-local-ring-sh" "(dimension and residue field)"]
theorem isNoetherianRing_and_ringKrullDim_etaleLocalRing (hX : IsNoetherianSpace X) :
    IsNoetherianRing (etaleLocalRing B S hS X.1 x) ∧
      ringKrullDim (etaleLocalRing B S hS X.1 x) =
        ringKrullDim (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) ∧
      ∃ φ : ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u →+*
          etaleLocalRing B S hS X.1 x, IsCanonicalStalkHom ha x φ ∧
        ∃ e : k ≃+* ResidueField (etaleLocalRing B S hS X.1 x),
          ∀ r, e (algebraMap _ k (residue _ r)) = residue _ (φ r) := by
  refine ⟨isNoetherianRing_etaleLocalRing_of_isLocallyNoetherian B S hS X.1 X.2 hX.2.2 x, ?_⟩
  obtain ⟨φ, hc, hφ⟩ := exists_isHenselization_etaleLocalRing ha x hu k
  let R := ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u
  let := φ.toAlgebra
  have : IsHenselization R k (etaleLocalRing B S hS X.1 x) := hφ
  obtain ⟨e, he⟩ := IsHenselization.exists_residueFieldEquiv (R := R) (L := k)
    (Rh := etaleLocalRing B S hS X.1 x)
  exact ⟨strictHenselization_ringKrullDim (A := R) k, φ, hc, e, he⟩

include ha hu in
/-- **Lemma 2.18** (`lem:preliminaries-etale-local-ring`), (1), the third assertion: in the
situation of `exists_isHenselization_etaleLocalRing`, the canonical homomorphism `𝒪_{U,u} ⟶ 𝒪_{X,x}`
is local and faithfully flat, and the maximal ideal of `𝒪_{U,u}` generates that of `𝒪_{X,x}`. This
is Lemma 2.17 (1), that is, Stacks Tag 07QM.

Source statement: "Moreover, $\mathcal{O}_{U,u} \to \mathcal{O}_{X,\overline{x}}$ is a faithfully
flat local homomorphism which maps the maximal ideal to a set of generators of the maximal
ideal." -/
@[paper Lan26m "lem:preliminaries-etale-local-ring-sh" "(homomorphism)"]
theorem exists_isHenselization_and_faithfullyFlat_etaleLocalRing :
    ∃ φ : ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u →+*
        etaleLocalRing B S hS X.1 x,
      letI := φ.toAlgebra
      IsCanonicalStalkHom ha x φ ∧
        IsHenselization (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) k
          (etaleLocalRing B S hS X.1 x) ∧
        φ.FaithfullyFlat ∧ IsLocalHom φ ∧
        (maximalIdeal _).map φ = maximalIdeal (etaleLocalRing B S hS X.1 x) := by
  obtain ⟨φ, hc, hφ⟩ := exists_isHenselization_etaleLocalRing ha x hu k
  let := φ.toAlgebra
  have : IsHenselization (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) k
    (etaleLocalRing B S hS X.1 x) := hφ
  exact ⟨φ, hc, hφ, IsHenselization.faithfullyFlat (L := k), IsHenselization.isLocalHom (L := k),
    IsHenselization.map_maximalIdeal (L := k)⟩

/-- A separable closure `k` of the residue field of a point of a scheme over `ℚ` is algebraically
closed. -/
theorem isAlgClosed_of_isSepClosure_residueField {T : Scheme.{u}} (q : T ⟶ Spec (.of (ULift.{u} ℚ)))
    (t : T) (k : Type v) [Field k] [Algebra (ResidueField (T.presheaf.stalk t)) k]
    [IsSepClosure (ResidueField (T.presheaf.stalk t)) k] : IsAlgClosed k := by
  let φ : ULift.{u} ℚ →+* k := (algebraMap (ResidueField (T.presheaf.stalk t)) k).comp
    ((residue _).comp ((T.presheaf.germ ⊤ t trivial).hom.comp
      (q.appTop.hom.comp (Scheme.ΓSpecIso (.of (ULift.{u} ℚ))).inv.hom)))
  have : CharZero k := charZero_of_injective_ringHom
    (f := φ.comp (ULift.ringEquiv.symm : ℚ ≃+* ULift.{u} ℚ).toRingHom) (RingHom.injective _)
  have : IsSepClosed k := IsSepClosure.sep_closed (ResidueField (T.presheaf.stalk t))
  infer_instance

include algk sepk in
/-- **Lemma 2.18** (`lem:preliminaries-etale-local-ring`), (1), the fourth assertion: let `X` be an
algebraic space over `ℚ` (`IsOverRat`), `U ⟶ X` a morphism from a scheme and `u` a point of `U`.
Then every separable closure `k` of `κ(u)` is algebraically closed.

Source statement: "If $X$ is over $\mathbb{Q}$, then $k$ is algebraically closed."

It holds for every morphism `U ⟶ X`, étale or not. -/
@[paper Lan26m "lem:preliminaries-etale-local-ring-sh" "(characteristic zero)"]
theorem isAlgClosed_of_isOverRat (hX : IsOverRat X) (a : Space.yonedaSpace B S hS U ⟶ X) :
    IsAlgClosed k := by
  obtain ⟨q⟩ := hX.nonempty_hom a
  exact isAlgClosed_of_isSepClosure_residueField q u k

/-- A morphism of algebraic spaces which is an isomorphism is étale. -/
theorem isEtale_hom_of_isIso {Y Z : AlgebraicSpaces B S hS} (f : Y ⟶ Z) [IsIso f] :
    Space.IsEtale B S hS f.hom :=
  have : IsIso f.hom := inferInstanceAs (IsIso ((ObjectProperty.ι _).map f))
  isEtale_of_isIso B S hS f.hom

/-- **Lemma 2.18** (`lem:preliminaries-etale-local-ring`), (1), the last assertion: let `X` be a
scheme, that is, let `a : U ⟶ X` be an isomorphism from a scheme, let `u` be a point of `U`, `x` a
geometric point of `X` over `u`, and `k` a separable closure of `κ(u)`. Then `a` is étale, and the
canonical homomorphism `𝒪_{U,u} ⟶ 𝒪_{X,x}` is a strict henselization with residue field `k`; it is
local and faithfully flat, and the maximal ideal of `𝒪_{U,u}` generates that of `𝒪_{X,x}`. If `X` is
Noetherian, then `𝒪_{X,x}` is a Noetherian local ring of the dimension of `𝒪_{U,u}`, with residue
field `k`.

Source statement: "Finally, if $X$ is a scheme, this applies to $U = X$ and $\mathcal{O}_{X,x}$." -/
@[paper Lan26m "lem:preliminaries-etale-local-ring-sh" "(schemes)"]
theorem exists_isHenselization_etaleLocalRing_of_isIso [IsIso a]
    (hu : ptsMap a ((pointsEquivScheme B S hS U).symm u) = x.image) :
    ∃ ha : Space.IsEtale B S hS a.hom,
    (∃ φ : ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u →+*
        etaleLocalRing B S hS X.1 x,
      letI := φ.toAlgebra
      IsCanonicalStalkHom ha x φ ∧
        IsHenselization (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) k
          (etaleLocalRing B S hS X.1 x) ∧
        φ.FaithfullyFlat ∧ IsLocalHom φ ∧
        (maximalIdeal _).map φ = maximalIdeal (etaleLocalRing B S hS X.1 x)) ∧
    (IsNoetherianSpace X → IsNoetherianRing (etaleLocalRing B S hS X.1 x) ∧
      ringKrullDim (etaleLocalRing B S hS X.1 x) =
        ringKrullDim (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) ∧
      ∃ φ : ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u →+*
          etaleLocalRing B S hS X.1 x, IsCanonicalStalkHom ha x φ ∧
        ∃ e : k ≃+* ResidueField (etaleLocalRing B S hS X.1 x),
          ∀ r, e (algebraMap _ k (residue _ r)) = residue _ (φ r)) :=
  ⟨isEtale_hom_of_isIso a,
    exists_isHenselization_and_faithfullyFlat_etaleLocalRing (isEtale_hom_of_isIso a) x hu k,
    isNoetherianRing_and_ringKrullDim_etaleLocalRing (isEtale_hom_of_isIso a) x hu k⟩

end FourierMukai.AlgebraicSpace
