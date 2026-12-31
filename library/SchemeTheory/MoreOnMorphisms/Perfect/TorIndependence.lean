/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/TorIndependence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.TotallySplit
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Preliminaries.MoreOnAlgebra.Tor.Independence
import Preliminaries.CommutativeAlgebra.Tor.Balancing.Naturality
import Preliminaries.MoreOnAlgebra.Tor.Flat

/-!
# Tor independence of schemes over a base

Two schemes over a base are Tor independent if, at all pairs of points with the same image in the
base, their local rings have vanishing higher Tor over the local ring of the base. Equivalently, the
rings of sections over all compatible triples of affine opens are Tor independent, or over those of
suitable affine open coverings.

## Main definitions

* `Algebra.TorIndependent`: two algebras over a commutative ring have vanishing higher Tor.
* `AlgebraicGeometry.TorIndependent`: the condition on the local rings.

## Main results

* `AlgebraicGeometry.torIndependent_tfae`: the equivalence of the three conditions.
* `AlgebraicGeometry.torIndependent_of_flat_left` and
  `AlgebraicGeometry.torIndependent_of_flat_right`: a flat scheme over the base is Tor independent
  of every scheme over the base.

## References

* [Stacks Project, Definition 15.62.1 (Tag 0660)](https://stacks.math.columbia.edu/tag/0660)
* [Stacks Project, Definition 36.22.2 (Tag 08IA)](https://stacks.math.columbia.edu/tag/08IA)
* [Stacks Project, Lemma 36.22.3 (Tag 0FXV)](https://stacks.math.columbia.edu/tag/0FXV)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry

universe u

namespace Algebra

/-- Two commutative algebras over `R` are Tor independent if their Tor modules in every positive
degree vanish. -/
def TorIndependent (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] : Prop :=
  ∀ p : ℕ, 0 < p →
    IsZero (((Tor (ModuleCat.{u} R) p).obj (ModuleCat.of R A)).obj (ModuleCat.of R B))

/-- Two algebras are Tor independent if and only if their Tor modules of positive degree vanish. -/
theorem torIndependent_iff (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] :
    TorIndependent R A B ↔
      ∀ p : ℕ, 0 < p →
        IsZero (((Tor (ModuleCat.{u} R) p).obj (ModuleCat.of R A)).obj (ModuleCat.of R B)) :=
  Iff.rfl

/-- A chosen positive-degree Tor module vanishes for Tor-independent algebras. -/
theorem TorIndependent.isZero {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (h : TorIndependent R A B) (p : ℕ) (hp : 0 < p) :
    IsZero (((Tor (ModuleCat.{u} R) p).obj (ModuleCat.of R A)).obj (ModuleCat.of R B)) := h p hp

end Algebra

namespace AlgebraicGeometry

/-- Two schemes over a common base are Tor independent if their local rings at every pair of points
with the same image are Tor independent over the local ring of the base. -/
@[stacks 08IA, sga "6 III 1.5", sga "5 III 6.2"]
def TorIndependent {S X Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) : Prop :=
  ∀ (x : X) (y : Y) (h : f.base x = g.base y),
    letI : Algebra (S.presheaf.stalk (f.base x)) (X.presheaf.stalk x) :=
      (f.stalkMap x).hom.toAlgebra
    letI : Algebra (S.presheaf.stalk (f.base x)) (Y.presheaf.stalk y) :=
      (eqToHom (congrArg (fun z ↦ S.presheaf.stalk z) h) ≫ g.stalkMap y).hom.toAlgebra
    Algebra.TorIndependent (S.presheaf.stalk (f.base x))
      (X.presheaf.stalk x) (Y.presheaf.stalk y)

/-- Tor-independent schemes have Tor-independent local rings at every pair of
points lying over the same point of the base. -/
theorem TorIndependent.at_stalks {S X Y : Scheme.{u}} {f : X ⟶ S} {g : Y ⟶ S}
    (H : TorIndependent f g) (x : X) (y : Y) (h : f.base x = g.base y) :
    letI : Algebra (S.presheaf.stalk (f.base x)) (X.presheaf.stalk x) :=
      (f.stalkMap x).hom.toAlgebra
    letI : Algebra (S.presheaf.stalk (f.base x)) (Y.presheaf.stalk y) :=
      (eqToHom (congrArg (fun z ↦ S.presheaf.stalk z) h) ≫ g.stalkMap y).hom.toAlgebra
    Algebra.TorIndependent (S.presheaf.stalk (f.base x))
      (X.presheaf.stalk x) (Y.presheaf.stalk y) := H x y h

private lemma torIndependent_iff_ringTheory
    (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] :
    Algebra.TorIndependent R A B ↔
      RingTheory.TorIndependence.TorIndependent R A B :=
  (RingTheory.TorIndependence.torIndependent_iff_isZero_tor R A B).symm

/-- Tor independence transports along compatible ring isomorphisms of the base and of the two
algebras. -/
lemma torIndependent_congr
    (R A B R' A' B' : Type u)
    [CommRing R] [CommRing A] [CommRing B]
    [CommRing R'] [CommRing A'] [CommRing B']
    [Algebra R A] [Algebra R B] [Algebra R' A'] [Algebra R' B']
    (eR : R ≃+* R') (eA : A ≃+* A') (eB : B ≃+* B')
    (hA : ∀ r, eA (algebraMap R A r) = algebraMap R' A' (eR r))
    (hB : ∀ r, eB (algebraMap R B r) = algebraMap R' B' (eR r)) :
    RingTheory.TorIndependence.TorIndependent R A B ↔
      RingTheory.TorIndependence.TorIndependent R' A' B' := by
  rw [RingTheory.TorIndependence.torIndependent_iff_isZero_tor,
    RingTheory.TorIndependence.torIndependent_iff_isZero_tor]
  let F := ModuleCat.restrictScalars eR.toRingHom
  have iso : ∀ (C C' : Type u) [CommRing C] [CommRing C'] [Algebra R C] [Algebra R' C']
      (e : C ≃+* C') (h : ∀ r, e (algebraMap R C r) = algebraMap R' C' (eR r)),
      ModuleCat.of R C ≅ F.obj (ModuleCat.of R' C') := fun C C' _ _ _ _ e h ↦
    LinearEquiv.toModuleIso (show C ≃ₗ[R] (F.obj (ModuleCat.of R' C')) from
      { toFun := e
        invFun := e.symm
        left_inv := e.left_inv
        right_inv := e.right_inv
        map_add' := e.map_add
        map_smul' := fun r a ↦ by
          change e (r • a) = (eR r) • e a
          rw [Algebra.smul_def, Algebra.smul_def, e.map_mul, h] })
  let iA := iso A A' eA hA
  let iB := iso B B' eB hB
  refine ⟨fun hzero i hi ↦ ?_, fun hzero i hi ↦ ?_⟩
  · apply (RingTheory.TorIndependence.isZero_tor_restrict_iff eR
      (ModuleCat.of R' A') (ModuleCat.of R' B') i).mp
    rw [← (((CategoryTheory.Tor (ModuleCat R) i).mapIso iA).app
      (F.obj (ModuleCat.of R' B'))).isZero_iff,
      ← (((CategoryTheory.Tor (ModuleCat R) i).obj (ModuleCat.of R A)).mapIso iB).isZero_iff]
    exact hzero i hi
  · rw [(((CategoryTheory.Tor (ModuleCat R) i).obj (ModuleCat.of R A)).mapIso iB).isZero_iff,
      (((CategoryTheory.Tor (ModuleCat R) i).mapIso iA).app
        (F.obj (ModuleCat.of R' B'))).isZero_iff]
    exact (RingTheory.TorIndependence.isZero_tor_restrict_iff eR
      (ModuleCat.of R' A') (ModuleCat.of R' B') i).mpr (hzero i hi)

/-- Transporting the germ of a section along an equality of points gives its germ at the other
point. -/
private lemma stalk_eqToHom_algebraMap
    {T : Scheme.{u}} (W : T.Opens) (x y : T) (hx : x ∈ W) (hy : y ∈ W)
    (hxy : x = y) (a : Γ(T, W)) :
    letI : Algebra Γ(T, W) (T.presheaf.stalk x) :=
      T.presheaf.algebra_section_stalk ⟨x, hx⟩
    letI : Algebra Γ(T, W) (T.presheaf.stalk y) :=
      T.presheaf.algebra_section_stalk ⟨y, hy⟩
    (eqToHom (congrArg (fun z ↦ T.presheaf.stalk z) hxy)).hom
      (algebraMap Γ(T, W) (T.presheaf.stalk x) a) =
    algebraMap Γ(T, W) (T.presheaf.stalk y) a := by
  cases hxy
  rfl

/-- Let `p` be a prime of an `R`-algebra `A` lying over `r`. Any localizations `R'` of `R` at `r`
and `A'` of `A` at `p`, with a compatible homomorphism between them, are canonically isomorphic to
`Localization.AtPrime` with its homomorphism. -/
private lemma algEquiv_algebraMap_atPrime {R A R' A' : Type u} [CommRing R] [CommRing A]
    [CommRing R'] [CommRing A'] [Algebra R A] [Algebra R R'] [Algebra A A'] [Algebra R' A']
    (r : PrimeSpectrum R) (p : PrimeSpectrum A) [IsLocalization.AtPrime R' r.asIdeal]
    [IsLocalization.AtPrime A' p.asIdeal] (hp : r.asIdeal = p.asIdeal.comap (algebraMap R A))
    (hA : ∀ a, algebraMap R' A' (algebraMap R R' a) = algebraMap A A' (algebraMap R A a))
    (z : R') :
    letI : p.asIdeal.LiesOver r.asIdeal := ⟨hp⟩
    letI := Localization.AtPrime.algebraOfLiesOver r.asIdeal p.asIdeal
    IsLocalization.algEquiv p.asIdeal.primeCompl A' (Localization.AtPrime p.asIdeal)
        (algebraMap R' A' z) =
      algebraMap (Localization.AtPrime r.asIdeal) (Localization.AtPrime p.asIdeal)
        (IsLocalization.algEquiv r.asIdeal.primeCompl R' (Localization.AtPrime r.asIdeal) z) := by
  have : p.asIdeal.LiesOver r.asIdeal := ⟨hp⟩
  let := Localization.AtPrime.algebraOfLiesOver r.asIdeal p.asIdeal
  let eR := IsLocalization.algEquiv r.asIdeal.primeCompl R' (Localization.AtPrime r.asIdeal)
  let eA := IsLocalization.algEquiv p.asIdeal.primeCompl A' (Localization.AtPrime p.asIdeal)
  have h : (eA : A' →+* Localization.AtPrime p.asIdeal).comp (algebraMap R' A') =
      (algebraMap (Localization.AtPrime r.asIdeal) _).comp (eR : R' →+* _) :=
    IsLocalization.ringHom_ext r.asIdeal.primeCompl <| RingHom.ext fun a ↦
      (congrArg eA (hA a)).trans <| (eA.commutes _).trans <|
        (IsScalarTower.algebraMap_apply R A _ a).symm.trans <|
          (IsScalarTower.algebraMap_apply R (Localization.AtPrime r.asIdeal) _ a).trans <|
            congrArg _ (eR.commutes a).symm
  exact DFunLike.congr_fun h z

/-- Let `p` and `q` be primes of the `R`-algebras `A` and `B` over the prime `r` of `R`. Tor
independence of localizations at `p` and `q` over a localization at `r` does not depend on the
choice of the localizations. -/
private lemma torIndependent_iff_atPrime {R A B R' A' B' : Type u} [CommRing R] [CommRing A]
    [CommRing B] [CommRing R'] [CommRing A'] [CommRing B'] [Algebra R A] [Algebra R B]
    [Algebra R R'] [Algebra A A'] [Algebra B B'] [Algebra R' A'] [Algebra R' B']
    (r : PrimeSpectrum R) (p : PrimeSpectrum A) (q : PrimeSpectrum B)
    [IsLocalization.AtPrime R' r.asIdeal] [IsLocalization.AtPrime A' p.asIdeal]
    [IsLocalization.AtPrime B' q.asIdeal] (hp : r.asIdeal = p.asIdeal.comap (algebraMap R A))
    (hq : r.asIdeal = q.asIdeal.comap (algebraMap R B))
    (hA : ∀ a, algebraMap R' A' (algebraMap R R' a) = algebraMap A A' (algebraMap R A a))
    (hB : ∀ a, algebraMap R' B' (algebraMap R R' a) = algebraMap B B' (algebraMap R B a)) :
    letI : p.asIdeal.LiesOver r.asIdeal := ⟨hp⟩
    letI : q.asIdeal.LiesOver r.asIdeal := ⟨hq⟩
    letI := Localization.AtPrime.algebraOfLiesOver r.asIdeal p.asIdeal
    letI := Localization.AtPrime.algebraOfLiesOver r.asIdeal q.asIdeal
    Algebra.TorIndependent R' A' B' ↔
      RingTheory.TorIndependence.TorIndependent (Localization.AtPrime r.asIdeal)
        (Localization.AtPrime p.asIdeal) (Localization.AtPrime q.asIdeal) := by
  have : p.asIdeal.LiesOver r.asIdeal := ⟨hp⟩
  have : q.asIdeal.LiesOver r.asIdeal := ⟨hq⟩
  let := Localization.AtPrime.algebraOfLiesOver r.asIdeal p.asIdeal
  let := Localization.AtPrime.algebraOfLiesOver r.asIdeal q.asIdeal
  rw [torIndependent_iff_ringTheory]
  exact torIndependent_congr _ _ _ _ _ _
    (IsLocalization.algEquiv r.asIdeal.primeCompl _ _).toRingEquiv
    (IsLocalization.algEquiv p.asIdeal.primeCompl _ _).toRingEquiv
    (IsLocalization.algEquiv q.asIdeal.primeCompl _ _).toRingEquiv
    (algEquiv_algebraMap_atPrime r p hp hA) (algEquiv_algebraMap_atPrime r q hq hB)

/-- Let `x` and `y` be points with the same image in `S`, lying in affine opens `U` and `V` which
map to the affine open `W`, and let `p`, `q` and `r` be the corresponding primes. The local rings at
`x` and `y` are Tor independent if and only if the localizations at `p` and `q` are. -/
private lemma torIndependent_stalk_iff {S X Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    {U : X.Opens} (hU : IsAffineOpen U) {V : Y.Opens} (hV : IsAffineOpen V)
    {W : S.Opens} (hW : IsAffineOpen W) (hUW : U ≤ f ⁻¹ᵁ W) (hVW : V ≤ g ⁻¹ᵁ W)
    {x : X} (hx : x ∈ U) {y : Y} (hy : y ∈ V) (hxy : f.base x = g.base y)
    {r : PrimeSpectrum Γ(S, W)} {p : PrimeSpectrum Γ(X, U)} {q : PrimeSpectrum Γ(Y, V)}
    (hr : hW.primeIdealOf ⟨f.base x, hUW hx⟩ = r) (hp : hU.primeIdealOf ⟨x, hx⟩ = p)
    (hq : hV.primeIdealOf ⟨y, hy⟩ = q)
    (hpr : r.asIdeal = p.asIdeal.comap (f.appLE W U hUW).hom)
    (hqr : r.asIdeal = q.asIdeal.comap (g.appLE W V hVW).hom) :
    letI : Algebra Γ(S, W) Γ(X, U) := (f.appLE W U hUW).hom.toAlgebra
    letI : Algebra Γ(S, W) Γ(Y, V) := (g.appLE W V hVW).hom.toAlgebra
    letI : p.asIdeal.LiesOver r.asIdeal := ⟨hpr⟩
    letI : q.asIdeal.LiesOver r.asIdeal := ⟨hqr⟩
    letI := Localization.AtPrime.algebraOfLiesOver r.asIdeal p.asIdeal
    letI := Localization.AtPrime.algebraOfLiesOver r.asIdeal q.asIdeal
    letI : Algebra (S.presheaf.stalk (f.base x)) (X.presheaf.stalk x) :=
      (f.stalkMap x).hom.toAlgebra
    letI : Algebra (S.presheaf.stalk (f.base x)) (Y.presheaf.stalk y) :=
      (eqToHom (congrArg (fun z ↦ S.presheaf.stalk z) hxy) ≫ g.stalkMap y).hom.toAlgebra
    Algebra.TorIndependent
        (S.presheaf.stalk (f.base x)) (X.presheaf.stalk x) (Y.presheaf.stalk y) ↔
      RingTheory.TorIndependence.TorIndependent (Localization.AtPrime r.asIdeal)
        (Localization.AtPrime p.asIdeal) (Localization.AtPrime q.asIdeal) := by
  subst hr hp hq
  let : Algebra Γ(S, W) Γ(X, U) := (f.appLE W U hUW).hom.toAlgebra
  let : Algebra Γ(S, W) Γ(Y, V) := (g.appLE W V hVW).hom.toAlgebra
  let : Algebra (S.presheaf.stalk (f.base x)) (X.presheaf.stalk x) :=
    (f.stalkMap x).hom.toAlgebra
  let : Algebra (S.presheaf.stalk (f.base x)) (Y.presheaf.stalk y) :=
    (eqToHom (congrArg (fun z ↦ S.presheaf.stalk z) hxy) ≫ g.stalkMap y).hom.toAlgebra
  let := S.presheaf.algebra_section_stalk ⟨f.base x, hUW hx⟩
  let := X.presheaf.algebra_section_stalk ⟨x, hx⟩
  let := Y.presheaf.algebra_section_stalk ⟨y, hy⟩
  have := hW.isLocalization_stalk ⟨f.base x, hUW hx⟩
  have := hU.isLocalization_stalk ⟨x, hx⟩
  have := hV.isLocalization_stalk ⟨y, hy⟩
  have key {Z : Scheme.{u}} (h : Z ⟶ S) {T : Z.Opens} (hT : T ≤ h ⁻¹ᵁ W) {z : Z} (hz : z ∈ T)
      (a : Γ(S, W)) : (h.stalkMap z).hom ((S.presheaf.germ W (h z) (hT hz)).hom a) =
        (Z.presheaf.germ T z hz).hom ((h.appLE W T hT).hom a) :=
    congr($(h.germ_stalkMap W z (hT hz)) a).trans (by simp [Scheme.Hom.appLE])
  refine torIndependent_iff_atPrime _ _ _ hpr hqr (key f hUW hx) fun a ↦ ?_
  refine Eq.trans ?_ (key g hVW hy a)
  exact congrArg (g.stalkMap y).hom (stalk_eqToHom_algebraMap W _ _ (hUW hx) (hVW hy) hxy a)

/-- For affine opens `U ⊆ f⁻¹ W`, a prime `p` of the sections on `U` over `r` corresponds to a point
of `U` whose image in `W` corresponds to `r`. -/
private lemma exists_primeIdealOf_eq {S X : Scheme.{u}} (f : X ⟶ S) {U : X.Opens}
    (hU : IsAffineOpen U) {W : S.Opens} (hW : IsAffineOpen W) (hUW : U ≤ f ⁻¹ᵁ W)
    {r : PrimeSpectrum Γ(S, W)} {p : PrimeSpectrum Γ(X, U)}
    (hpr : r.asIdeal = p.asIdeal.comap (f.appLE W U hUW).hom) :
    ∃ (x : X) (hx : x ∈ U), hU.primeIdealOf ⟨x, hx⟩ = p ∧
      hW.primeIdealOf ⟨f.base x, hUW hx⟩ = r ∧ f.base x = hW.fromSpec r := by
  have hp : hU.primeIdealOf (hU.isoSpec.inv p) = p :=
    congrArg (fun k : Spec Γ(X, U) ⟶ Spec Γ(X, U) ↦ k p) hU.isoSpec.inv_hom_id
  have hr : hW.primeIdealOf ⟨f.base (hU.isoSpec.inv p).1, hUW (hU.isoSpec.inv p).2⟩ = r := by
    refine PrimeSpectrum.ext (.trans (congrArg PrimeSpectrum.asIdeal
      (IsAffineOpen.comap_primeIdealOf_appLE W hW U hU hUW (hU.isoSpec.inv p).2).symm) ?_)
    exact (congrArg (fun q ↦ (PrimeSpectrum.comap (f.appLE W U hUW).hom q).asIdeal) hp).trans
      hpr.symm
  exact ⟨_, _, hp, hr,
    (hW.fromSpec_primeIdealOf ⟨_, hUW (hU.isoSpec.inv p).2⟩).symm.trans (congrArg hW.fromSpec hr)⟩

/-- If `f` and `g` are Tor independent, so are the rings of sections over affine opens. -/
private lemma torIndependent_sections {S X Y : Scheme.{u}} {f : X ⟶ S} {g : Y ⟶ S}
    (h : TorIndependent f g) {U : X.Opens} (hU : IsAffineOpen U) {V : Y.Opens}
    (hV : IsAffineOpen V) {W : S.Opens} (hW : IsAffineOpen W) (hUW : U ≤ f ⁻¹ᵁ W)
    (hVW : V ≤ g ⁻¹ᵁ W) :
    letI : Algebra Γ(S, W) Γ(X, U) := (f.appLE W U hUW).hom.toAlgebra
    letI : Algebra Γ(S, W) Γ(Y, V) := (g.appLE W V hVW).hom.toAlgebra
    Algebra.TorIndependent Γ(S, W) Γ(X, U) Γ(Y, V) := by
  let : Algebra Γ(S, W) Γ(X, U) := (f.appLE W U hUW).hom.toAlgebra
  let : Algebra Γ(S, W) Γ(Y, V) := (g.appLE W V hVW).hom.toAlgebra
  have hloc := (RingTheory.TorIndependence.torIndependent_localizations_tfae
    Γ(S, W) Γ(X, U) Γ(Y, V)).out 2 1
  refine (torIndependent_iff_ringTheory _ _ _).2 (hloc.1 fun r p q hp hq ↦ ?_)
  obtain ⟨x, hx, hxp, hxr, hxs⟩ := exists_primeIdealOf_eq f hU hW hUW hp
  obtain ⟨y, hy, hyq, -, hys⟩ := exists_primeIdealOf_eq g hV hW hVW hq
  exact (torIndependent_stalk_iff f g hU hV hW hUW hVW hx hy (hxs.trans hys.symm) hxr hxp hyq
    hp hq).1 (h x y (hxs.trans hys.symm))

/-- If the rings of sections over affine opens are Tor independent, so are the local rings at points
of these opens. -/
private lemma torIndependent_stalk {S X Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    {U : X.Opens} (hU : IsAffineOpen U) {V : Y.Opens} (hV : IsAffineOpen V) {W : S.Opens}
    (hW : IsAffineOpen W) (hUW : U ≤ f ⁻¹ᵁ W) (hVW : V ≤ g ⁻¹ᵁ W) {x : X} (hx : x ∈ U) {y : Y}
    (hy : y ∈ V) (hxy : f.base x = g.base y)
    (h : letI : Algebra Γ(S, W) Γ(X, U) := (f.appLE W U hUW).hom.toAlgebra
      letI : Algebra Γ(S, W) Γ(Y, V) := (g.appLE W V hVW).hom.toAlgebra
      Algebra.TorIndependent Γ(S, W) Γ(X, U) Γ(Y, V)) :
    letI : Algebra (S.presheaf.stalk (f.base x)) (X.presheaf.stalk x) :=
      (f.stalkMap x).hom.toAlgebra
    letI : Algebra (S.presheaf.stalk (f.base x)) (Y.presheaf.stalk y) :=
      (eqToHom (congrArg (fun z ↦ S.presheaf.stalk z) hxy) ≫ g.stalkMap y).hom.toAlgebra
    Algebra.TorIndependent (S.presheaf.stalk (f.base x)) (X.presheaf.stalk x)
      (Y.presheaf.stalk y) := by
  let : Algebra Γ(S, W) Γ(X, U) := (f.appLE W U hUW).hom.toAlgebra
  let : Algebra Γ(S, W) Γ(Y, V) := (g.appLE W V hVW).hom.toAlgebra
  have hp := congrArg PrimeSpectrum.asIdeal
    (IsAffineOpen.comap_primeIdealOf_appLE W hW U hU hUW hx).symm
  have hq := congrArg PrimeSpectrum.asIdeal
    ((congrArg hW.primeIdealOf
      (Subtype.ext hxy : (⟨f.base x, hUW hx⟩ : W) = ⟨g.base y, hVW hy⟩)).trans
      (IsAffineOpen.comap_primeIdealOf_appLE W hW V hV hVW hy).symm)
  have hloc := (RingTheory.TorIndependence.torIndependent_localizations_tfae
    Γ(S, W) Γ(X, U) Γ(Y, V)).out 1 2
  exact (torIndependent_stalk_iff f g hU hV hW hUW hVW hx hy hxy rfl rfl rfl
    hp hq).2 (hloc.1 ((torIndependent_iff_ringTheory _ _ _).1 h) _ _ _ hp hq)

/-- Tor independence of two schemes over a base can be checked on every compatible triple of affine
opens, or on affine open coverings of the base and of the two inverse images. -/
@[stacks 0FXV, sga "6 III 1.5" "affine/local criterion"]
theorem torIndependent_tfae {S X Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) :
    List.TFAE [
      TorIndependent f g,
      ∀ (U : X.Opens) (_ : IsAffineOpen U)
        (V : Y.Opens) (_ : IsAffineOpen V)
        (W : S.Opens) (_ : IsAffineOpen W)
        (hUW : U ≤ f ⁻¹ᵁ W) (hVW : V ≤ g ⁻¹ᵁ W),
        letI : Algebra Γ(S, W) Γ(X, U) := (f.appLE W U hUW).hom.toAlgebra
        letI : Algebra Γ(S, W) Γ(Y, V) := (g.appLE W V hVW).hom.toAlgebra
        Algebra.TorIndependent Γ(S, W) Γ(X, U) Γ(Y, V),
      ∃ (I : Type u) (W : I → S.Opens),
        ((⨆ i, W i) = ⊤) ∧
          ((∀ i, IsAffineOpen (W i)) ∧
            ∀ i, ∃ (J : Type u) (U : J → X.Opens)
              (hU : (⨆ j, U j) = f ⁻¹ᵁ W i),
              (∀ j, IsAffineOpen (U j)) ∧
                ∃ (K : Type u) (V : K → Y.Opens)
                  (hV : (⨆ k, V k) = g ⁻¹ᵁ W i),
                  (∀ k, IsAffineOpen (V k)) ∧
                    ∀ j k,
                      let hUW : U j ≤ f ⁻¹ᵁ W i := (le_iSup U j).trans hU.le
                      let hVW : V k ≤ g ⁻¹ᵁ W i := (le_iSup V k).trans hV.le
                      letI : Algebra Γ(S, W i) Γ(X, U j) :=
                        (f.appLE (W i) (U j) hUW).hom.toAlgebra
                      letI : Algebra Γ(S, W i) Γ(Y, V k) :=
                        (g.appLE (W i) (V k) hVW).hom.toAlgebra
                      Algebra.TorIndependent
                        Γ(S, W i) Γ(X, U j) Γ(Y, V k))] := by
  tfae_have 1 → 2 := fun h _ hU _ hV _ hW hUW hVW ↦ torIndependent_sections h hU hV hW hUW hVW
  tfae_have 2 → 3 := by
    intro h
    let I := S.affineOpens
    refine ⟨I, fun i ↦ i.1, ?_, fun i ↦ i.2, fun i ↦ ?_⟩
    · simpa [I] using iSup_affineOpens_eq_top S
    let J := {U : X.affineOpens // (U : X.Opens) ≤ f ⁻¹ᵁ (i : S.Opens)}
    let K := {V : Y.affineOpens // (V : Y.Opens) ≤ g ⁻¹ᵁ (i : S.Opens)}
    refine ⟨J, fun j ↦ j.1.1, le_antisymm (iSup_le fun j ↦ j.2) fun x hx ↦ ?_, fun j ↦ j.1.2,
      K, fun k ↦ k.1.1, le_antisymm (iSup_le fun k ↦ k.2) fun y hy ↦ ?_, fun k ↦ k.1.2,
      fun j k ↦ h _ j.1.2 _ k.1.2 i.1 i.2 j.2 k.2⟩
    · obtain ⟨U, hU, hxU, hsub⟩ := exists_isAffineOpen_mem_and_subset hx
      exact le_iSup (fun j : J ↦ (j.1 : X.Opens)) ⟨⟨U, hU⟩, hsub⟩ hxU
    · obtain ⟨V, hV, hyV, hsub⟩ := exists_isAffineOpen_mem_and_subset hy
      exact le_iSup (fun k : K ↦ (k.1 : Y.Opens)) ⟨⟨V, hV⟩, hsub⟩ hyV
  tfae_have 3 → 1 := by
    rintro ⟨I, W, hcover, hWaff, hdata⟩ x y hxy
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (show f.base x ∈ ⨆ i, W i by simp [hcover])
    obtain ⟨J, U, hUcover, hUaff, K, V, hVcover, hVaff, htor⟩ := hdata i
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hUcover ▸ hi : x ∈ ⨆ j, U j)
    obtain ⟨k, hk⟩ := Opens.mem_iSup.mp (hVcover ▸ (hxy ▸ hi : g.base y ∈ W i) : y ∈ ⨆ k, V k)
    exact torIndependent_stalk f g (hUaff j) (hVaff k) (hWaff i) ((le_iSup U j).trans hUcover.le)
      ((le_iSup V k).trans hVcover.le) hj hk hxy (htor j k)
  tfae_finish

/-- Tor independence of algebras is symmetric. -/
theorem _root_.Algebra.TorIndependent.symm {R A B : Type u} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] (hAB : Algebra.TorIndependent R A B) :
    Algebra.TorIndependent R B A := by
  intro p hp
  obtain ⟨e⟩ := nonempty_tor_iso_flip R p
  exact (hAB p hp).of_iso ((e.app (ModuleCat.of R B)).app (ModuleCat.of R A))

/-- Tor independence of two schemes over a base is symmetric. -/
theorem TorIndependent.symm {S X Y : Scheme.{u}} {f : X ⟶ S} {g : Y ⟶ S}
    (H : TorIndependent f g) : TorIndependent g f := by
  have H2 := ((torIndependent_tfae f g).out 1 2).mp H
  refine ((torIndependent_tfae g f).out 1 2).mpr fun V hV U hU W hW hVW hUW ↦ ?_
  let : Algebra Γ(S, W) Γ(Y, V) := (g.appLE W V hVW).hom.toAlgebra
  let : Algebra Γ(S, W) Γ(X, U) := (f.appLE W U hUW).hom.toAlgebra
  exact (H2 U hU V hV W hW hUW hVW).symm

/-! ### Tor independence from flatness -/

/-- A flat morphism is Tor independent from every other morphism to its target. -/
theorem torIndependent_of_flat_left {S X Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) [Flat f] :
    TorIndependent f g := by
  intro x y h p hp
  let : Algebra (S.presheaf.stalk (f.base x)) (X.presheaf.stalk x) :=
    (f.stalkMap x).hom.toAlgebra
  have : Module.Flat (S.presheaf.stalk (f.base x)) (X.presheaf.stalk x) := Flat.stalkMap f x
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  exact isZero_Tor_succ_of_flat _ _ k

/-- Every morphism is Tor independent from a flat morphism to the same target. -/
theorem torIndependent_of_flat_right {S X Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) [Flat g] :
    TorIndependent f g :=
  (torIndependent_of_flat_left g f).symm

end AlgebraicGeometry
