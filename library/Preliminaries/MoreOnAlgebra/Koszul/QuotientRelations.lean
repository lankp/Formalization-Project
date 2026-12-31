/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Preliminaries.MoreOnAlgebra.Relations

/-!
# The first Koszul homology of a quotient ring

Let $Q\to R$ be a surjection of rings with kernel $\mathfrak A$, and let $s=(s_1,\dots,s_e)$ be a
sequence in `Q` with $H_1(s)=0$ generating an ideal $\mathfrak M\supseteq\mathfrak A$.  The first
homology of the Koszul complex `E` of the images of `s` in `R` is
$$H_1(E)\cong\mathfrak A/\mathfrak M\mathfrak A=\mathfrak A\otimes_QQ/\mathfrak M,$$
the class of the cycle $\sum_i\bar w_ix_i$ corresponding to that of $\sum_iw_is_i$.  The isomorphism
is natural in `R`.

## Main definitions

* `Koszul.h1QuotientEquiv`: the isomorphism.

## Main results

* `Koszul.h1QuotientEquiv_toH1`: its value on the class of a cycle.
* `Koszul.h1QuotientEquiv_h1Map`: the commutative diagram for $Q\to R'\to R$.
* `Koszul.span_range_toH1_eq_top`, `Koszul.mem_of_sum_smul_toH1_eq_zero`: the cycles given by a
  minimal set of generators of $\mathfrak A$ represent a basis of $H_1(E)$.
* `Koszul.h1Map_injective`, `Koszul.mem_maximalIdeal_of_sum_mem_relSpan`: the independence of the
  images of these cycles for a larger ideal.

## Implementation notes

$H_1(E)$ is the module of relations among the images of `s` modulo the trivial relations, by
AxiomMath's `Koszul.h1ConcreteIso`.

## References

* [Gul71] T. H. Gulliksen, *A homological characterization of local complete intersections*.

## Tags

Koszul complex, relations, local ring
-/

@[expose] public section

open IsLocalRing

namespace Koszul

/-- The module of relations among a sequence modulo the trivial relations, which is the first
homology of its Koszul complex (AxiomMath's `Koszul.h1ConcreteIso`).  An abbreviation, so that the
module structure of a quotient applies. -/
abbrev H1Relations {A : Type*} [CommRing A] {e : ℕ} (t : Fin e → A) : Type _ :=
  LinearMap.ker (seqDual t) ⧸ (relSpan t).comap (LinearMap.ker (seqDual t)).subtype

section

variable {Q R : Type*} [CommRing Q] [CommRing R] [Algebra Q R] {e : ℕ} (s : Fin e → Q)

/-- A combination of trivial relations among the images of $s_1,\dots,s_e$ under a surjection is the
image of a combination of trivial relations among $s_1,\dots,s_e$. -/
theorem exists_mem_relSpan_map_eq (hR : Function.Surjective (algebraMap Q R)) {v : Fin e → R}
    (hv : v ∈ relSpan (algebraMap Q R ∘ s)) : ∃ w ∈ relSpan s, algebraMap Q R ∘ w = v := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hv
    refine ⟨trivRel s i j, trivRel_mem_relSpan s i j, funext fun k ↦ ?_⟩
    simp [trivRel, Pi.single_apply, apply_ite (algebraMap Q R)]
  | zero => exact ⟨0, zero_mem _, funext fun _ ↦ map_zero _⟩
  | add v v' _ _ hv hv' =>
    obtain ⟨w, hw, rfl⟩ := hv
    obtain ⟨w', hw', rfl⟩ := hv'
    exact ⟨w + w', add_mem hw hw', funext fun _ ↦ map_add _ _ _⟩
  | smul r v _ hv =>
    obtain ⟨w, hw, rfl⟩ := hv
    obtain ⟨r, rfl⟩ := hR r
    exact ⟨r • w, Submodule.smul_mem _ r hw, funext fun _ ↦ map_mul _ _ _⟩

variable {s} in
/-- The images in `R` of the trivial relations among `s` are trivial relations. -/
theorem map_mem_relSpan {w : Fin e → Q} (hw : w ∈ relSpan s) :
    algebraMap Q R ∘ w ∈ relSpan (algebraMap Q R ∘ s) := by
  induction hw using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hv
    convert trivRel_mem_relSpan (algebraMap Q R ∘ s) i j using 1
    funext k
    simp [trivRel, Pi.single_apply, apply_ite (algebraMap Q R)]
  | zero => convert zero_mem (relSpan (algebraMap Q R ∘ s)) using 1; ext; simp
  | add v v' _ _ hv hv' =>
    convert add_mem hv hv' using 1
    exact funext fun _ ↦ map_add _ _ _
  | smul r v _ hv =>
    convert Submodule.smul_mem _ (algebraMap Q R r) hv using 1
    exact funext fun _ ↦ map_mul _ _ _

/-- The linear form of the images of `s` on the image of `w`. -/
theorem seqDual_map (w : Fin e → Q) :
    seqDual (algebraMap Q R ∘ s) (algebraMap Q R ∘ w) = algebraMap Q R (seqDual s w) := by
  simp [seqDual_apply]

variable (R) in
/-- The families $w\in Q^e$ with $\sum_iw_is_i$ in the kernel $\mathfrak A$ of $Q\to R$. -/
noncomputable def liftedRelations : Submodule Q (Fin e → Q) :=
  Submodule.comap (seqDual s : (Fin e → Q) →ₗ[Q] Q) (RingHom.ker (algebraMap Q R))

variable (R) in
/-- The class in $H_1(E)$ of the cycle $\sum_i\bar w_ix_i$, for $\sum_iw_is_i\in\mathfrak A$. -/
noncomputable def toH1 : liftedRelations R s →ₗ[Q] H1Relations (algebraMap Q R ∘ s) where
  toFun w := Submodule.Quotient.mk ⟨algebraMap Q R ∘ w, by
    rw [LinearMap.mem_ker, seqDual_map]
    exact w.2⟩
  map_add' w w' := congrArg Submodule.Quotient.mk (Subtype.ext (funext fun _ ↦ map_add _ _ _))
  map_smul' r w := congrArg Submodule.Quotient.mk (Subtype.ext (funext fun i ↦
    (map_mul (algebraMap Q R) r (w.1 i)).trans (Algebra.smul_def _ _).symm))

variable (R) in
/-- The class of $\sum_iw_is_i$ in $\mathfrak A/\mathfrak M\mathfrak A$. -/
noncomputable def toKerQuotient : liftedRelations R s →ₗ[Q] RingHom.ker (algebraMap Q R) ⧸
    (Ideal.span (Set.range s) • ⊤ : Submodule Q (RingHom.ker (algebraMap Q R))) :=
  (Submodule.mkQ _).comp (LinearMap.restrict (seqDual s : (Fin e → Q) →ₗ[Q] Q) fun _ h ↦ h)

/-- Let `s` be a finite sequence in `Q`, and let `E` be the Koszul complex of its images in `R`,
with basis $x_i$ in degree one. If `Q → R` is surjective with kernel $\mathfrak A$, every class in
$H_1(E)$ is the class of a cycle $\sum_i\bar w_ix_i$ with $\sum_iw_is_i\in\mathfrak A$. -/
theorem toH1_surjective (hR : Function.Surjective (algebraMap Q R)) :
    Function.Surjective (toH1 R s) := by
  intro x
  obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  choose w hw using fun i ↦ hR (v i)
  obtain rfl : algebraMap Q R ∘ w = v := funext hw
  rw [LinearMap.mem_ker, seqDual_map] at hv
  exact ⟨⟨w, hv⟩, rfl⟩

/-- If the sequence `s` generates an ideal $\mathfrak M$ which contains the kernel $\mathfrak A$ of
`Q → R`, every class in $\mathfrak A/\mathfrak M\mathfrak A$ is the class of an element
$\sum_iw_is_i\in\mathfrak A$. -/
theorem toKerQuotient_surjective
    (hs : RingHom.ker (algebraMap Q R) ≤ Ideal.span (Set.range s)) :
    Function.Surjective (toKerQuotient R s) := by
  intro x
  obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun Q).1 (hs ha)
  have hw : seqDual s w = a := by simpa [seqDual_apply] using hw
  subst hw
  exact ⟨⟨w, ha⟩, rfl⟩

/-- The class of $\sum_iw_is_i$ in $\mathfrak A/\mathfrak M\mathfrak A$ vanishes if and only if
$\sum_iw_is_i=\sum_ia_is_i$ with $a_i\in\mathfrak A$. -/
theorem toKerQuotient_eq_zero_iff (w : liftedRelations R s) : toKerQuotient R s w = 0 ↔
    ∃ a : Fin e → Q, (∀ i, algebraMap Q R (a i) = 0) ∧ seqDual s a = seqDual s w := by
  refine (Submodule.Quotient.mk_eq_zero _).trans ?_
  rw [Submodule.mem_smul_top_iff, smul_eq_mul, mul_comm, ← smul_eq_mul]
  refine (Submodule.mem_ideal_smul_span_iff_exists_sum _ s _).trans ⟨?_, ?_⟩
  · rintro ⟨a, ha, haw⟩
    refine ⟨a, ha, ?_⟩
    rw [seqDual_apply, ← Finsupp.sum_fintype a (fun i c ↦ c * s i) fun _ ↦ zero_mul _]
    exact haw
  · rintro ⟨a, ha, haw⟩
    refine ⟨Finsupp.equivFunOnFinite.symm a, ha, ?_⟩
    exact (Finsupp.sum_fintype _ (fun i c ↦ c • s i) fun _ ↦ zero_smul _ _).trans
      ((seqDual_apply s a).symm.trans haw)

/-- Let `Q → R` be surjective with kernel $\mathfrak A$, let `s` be a finite sequence in `Q` with
$H_1(s) = 0$, let $\mathfrak M$ be the ideal generated by `s`, and let `E` be the Koszul complex of
the images of `s` in `R`, with basis $x_i$ in degree one. For a family `w` with
$\sum_iw_is_i\in\mathfrak A$, the class of the cycle $\sum_i\bar w_ix_i$ in $H_1(E)$ vanishes
exactly when the class of $\sum_iw_is_i$ in $\mathfrak A/\mathfrak M\mathfrak A$ does. -/
theorem ker_toH1 (hR : Function.Surjective (algebraMap Q R)) (hreg : IsH1Regular s) :
    LinearMap.ker (toH1 R s) = LinearMap.ker (toKerQuotient R s) := by
  ext w
  rw [LinearMap.mem_ker, LinearMap.mem_ker, toKerQuotient_eq_zero_iff]
  have h : toH1 R s w = 0 ↔ algebraMap Q R ∘ w.1 ∈ relSpan (algebraMap Q R ∘ s) :=
    Submodule.Quotient.mk_eq_zero _
  rw [h]
  constructor
  · intro h
    obtain ⟨v, hv, hvw⟩ := exists_mem_relSpan_map_eq s hR h
    refine ⟨w - v, fun i ↦ ?_, ?_⟩
    · have := congrFun hvw i
      simp only [Function.comp_apply] at this
      simp [this]
    · rw [map_sub, show seqDual s v = 0 from relSpan_le_ker s hv, sub_zero]
  · rintro ⟨a, ha, haw⟩
    have := (isH1Regular_iff_ker_le_relSpan s).1 hreg (x := w - a) (by
      rw [LinearMap.mem_ker, map_sub, haw, sub_self])
    convert map_mem_relSpan (R := R) this using 1
    funext i
    simp [ha]

variable (R) in
/-- **The first Koszul homology of a quotient ring.**  Let $Q\to R$ be surjective with kernel
$\mathfrak A$, and let `s` be a sequence in `Q` with $H_1(s)=0$ which generates an ideal $\mathfrak
M\supseteq\mathfrak A$.  Then $H_1(E)\cong\mathfrak A/\mathfrak M\mathfrak A$ for the Koszul complex
`E` of the images of `s` in `R`.

This is the isomorphism $H_1(E)\cong\mathfrak A\otimes k$ of the commutative diagram in the proof of
the theorem of [Gul71], where $\mathfrak M$ is the maximal ideal of a regular local ring `Q`. -/
noncomputable def h1QuotientEquiv (hR : Function.Surjective (algebraMap Q R)) (hreg : IsH1Regular s)
    (hs : RingHom.ker (algebraMap Q R) ≤ Ideal.span (Set.range s)) :
    H1Relations (algebraMap Q R ∘ s) ≃ₗ[Q] RingHom.ker (algebraMap Q R) ⧸
      (Ideal.span (Set.range s) • ⊤ : Submodule Q (RingHom.ker (algebraMap Q R))) :=
  ((toH1 R s).quotKerEquivOfSurjective (toH1_surjective s hR)).symm.trans
    ((Submodule.quotEquivOfEq _ _ (ker_toH1 s hR hreg)).trans
      ((toKerQuotient R s).quotKerEquivOfSurjective (toKerQuotient_surjective s hs)))

/-- The isomorphism maps the class of the cycle $\sum_i\bar w_ix_i$ to that of $\sum_iw_is_i$. -/
@[simp]
theorem h1QuotientEquiv_toH1 (hR : Function.Surjective (algebraMap Q R)) (hreg : IsH1Regular s)
    (hs : RingHom.ker (algebraMap Q R) ≤ Ideal.span (Set.range s)) (w : liftedRelations R s) :
    h1QuotientEquiv R s hR hreg hs (toH1 R s w) = toKerQuotient R s w := by
  have : ((toH1 R s).quotKerEquivOfSurjective (toH1_surjective s hR)).symm (toH1 R s w) =
      Submodule.Quotient.mk w :=
    (LinearEquiv.symm_apply_eq _).2 rfl
  exact congrArg ((Submodule.quotEquivOfEq _ _ (ker_toH1 s hR hreg)).trans
    ((toKerQuotient R s).quotKerEquivOfSurjective (toKerQuotient_surjective s hs))) this

end

section Diagram

variable {Q R' R : Type*} [CommRing Q] [CommRing R'] [CommRing R] [Algebra Q R'] [Algebra Q R]
  [Algebra R' R] [IsScalarTower Q R' R] {e : ℕ} (s : Fin e → Q)

variable (Q R' R) in
/-- The kernel of $Q\to R'$ lies in that of $Q\to R'\to R$. -/
theorem ker_algebraMap_le : RingHom.ker (algebraMap Q R') ≤ RingHom.ker (algebraMap Q R) :=
  fun x hx ↦ by
    rw [RingHom.mem_ker] at hx ⊢
    rw [IsScalarTower.algebraMap_apply Q R' R, hx, map_zero]

variable (R' R) in
/-- The map of relations induced by $R'\to R$. -/
def relationsMap : LinearMap.ker (seqDual (algebraMap Q R' ∘ s)) →ₗ[Q]
    LinearMap.ker (seqDual (algebraMap Q R ∘ s)) where
  toFun v := ⟨algebraMap R' R ∘ v.1, by
    have h := seqDual_map (R := R) (algebraMap Q R' ∘ s) v.1
    rw [show seqDual (algebraMap Q R' ∘ s) v.1 = 0 from v.2, map_zero] at h
    rwa [LinearMap.mem_ker, IsScalarTower.algebraMap_eq Q R' R]⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add _ _ _)
  map_smul' r v := Subtype.ext (funext fun i ↦
    (IsScalarTower.toAlgHom Q R' R).toLinearMap.map_smul r (v.1 i))

variable (R' R) in
/-- The map $H_1(E')\to H_1(E)$ induced by $R'\to R$, for the Koszul complexes `E'` and `E` of the
images of `s` in $R'$ and in `R`. -/
noncomputable def h1Map :
    H1Relations (algebraMap Q R' ∘ s) →ₗ[Q] H1Relations (algebraMap Q R ∘ s) :=
  ((Submodule.Quotient.restrictScalarsEquiv Q _).toLinearMap.comp
    (Submodule.mapQ (Submodule.restrictScalars Q _) (Submodule.restrictScalars Q _)
      (relationsMap R' R s) fun v hv ↦ by
        have := map_mem_relSpan (R := R) (s := algebraMap Q R' ∘ s) hv
        rwa [← Function.comp_assoc, ← RingHom.coe_comp,
          ← IsScalarTower.algebraMap_eq] at this)).comp
    (Submodule.Quotient.restrictScalarsEquiv Q _).symm.toLinearMap

/-- The map $H_1(E')\to H_1(E)$ on the class of the cycle $\sum_i\bar w_ix_i$. -/
theorem h1Map_toH1 (w : liftedRelations R' s) : h1Map R' R s (toH1 R' s w) =
    toH1 R s ⟨w, ker_algebraMap_le Q R' R w.2⟩ := by
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun i ↦ ?_))
  exact (IsScalarTower.algebraMap_apply Q R' R _).symm

/-- **The commutative diagram** in the proof of the theorem of [Gul71]: for surjections $Q\to R'\to
R$ with kernels $\mathfrak A'\subseteq\mathfrak A$, the isomorphisms $H_1(E')\cong\mathfrak
A'/\mathfrak M\mathfrak A'$ and $H_1(E)\cong\mathfrak A/\mathfrak M\mathfrak A$ are compatible with
the map $H_1(E')\to H_1(E)$ and the map induced by the inclusion. -/
theorem h1QuotientEquiv_h1Map (hR' : Function.Surjective (algebraMap Q R'))
    (hR : Function.Surjective (algebraMap Q R)) (hreg : IsH1Regular s)
    (hs : RingHom.ker (algebraMap Q R) ≤ Ideal.span (Set.range s))
    (x : H1Relations (algebraMap Q R' ∘ s)) :
    h1QuotientEquiv R s hR hreg hs (h1Map R' R s x) =
      Submodule.mapQ _ _ (Submodule.inclusion (ker_algebraMap_le Q R' R))
        (Submodule.smul_top_le_comap_smul_top _ _)
        (h1QuotientEquiv R' s hR' hreg ((ker_algebraMap_le Q R' R).trans hs) x) := by
  obtain ⟨w, rfl⟩ := toH1_surjective s hR' x
  rw [h1Map_toH1, h1QuotientEquiv_toH1]
  exact (congrArg (Submodule.mapQ _ _ (Submodule.inclusion (ker_algebraMap_le Q R' R))
    (Submodule.smul_top_le_comap_smul_top _ _))
      (h1QuotientEquiv_toH1 (R := R') s hR' hreg _ w)).symm

/-- If the map $\mathfrak A'/\mathfrak M\mathfrak A'\to\mathfrak A/\mathfrak M\mathfrak A$ is
injective, so is the map $H_1(E')\to H_1(E)$, by the commutative diagram `h1QuotientEquiv_h1Map`. -/
theorem h1Map_injective (hR' : Function.Surjective (algebraMap Q R'))
    (hR : Function.Surjective (algebraMap Q R)) (hreg : IsH1Regular s)
    (hs : RingHom.ker (algebraMap Q R) ≤ Ideal.span (Set.range s))
    (h : ∀ x ∈ RingHom.ker (algebraMap Q R'),
      x ∈ Ideal.span (Set.range s) * RingHom.ker (algebraMap Q R) →
        x ∈ Ideal.span (Set.range s) * RingHom.ker (algebraMap Q R')) :
    Function.Injective (h1Map R' R s) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨w, rfl⟩ := toH1_surjective s hR' x
  have h1 := h1QuotientEquiv_h1Map s hR' hR hreg hs (toH1 R' s w)
  rw [hx, map_zero, h1QuotientEquiv_toH1] at h1
  refine (h1QuotientEquiv R' s hR' hreg ((ker_algebraMap_le Q R' R).trans hs)).injective ?_
  rw [h1QuotientEquiv_toH1, map_zero]
  refine (Submodule.Quotient.mk_eq_zero _).2 ((Submodule.mem_smul_top_iff _ _ _).2 (h _ w.2 ?_))
  exact (Submodule.mem_smul_top_iff _ _ _).1 ((Submodule.Quotient.mk_eq_zero _).1 h1.symm)

end Diagram

section Basis

variable {Q R' R : Type*} [CommRing Q] [CommRing R'] [CommRing R] [Algebra Q R'] [Algebra Q R]
  [Algebra R' R] [IsScalarTower Q R' R] {e c : ℕ} (s : Fin e → Q)

/-- The linear form of `s` on a combination of families in `liftedRelations`. -/
theorem seqDual_sum_smul (w : Fin c → liftedRelations R s) (r : Fin c → Q) :
    seqDual s ((∑ j, r j • w j : liftedRelations R s) : Fin e → Q) =
      ∑ j, r j * seqDual s (w j) := by
  simp

/-- If the elements $\sum_iw_{ij}s_i$ generate $\mathfrak A$, the classes of the cycles
$\sum_i\bar w_{ij}x_i$ generate $H_1(E)$. -/
theorem span_range_toH1_eq_top (hR : Function.Surjective (algebraMap Q R)) (hreg : IsH1Regular s)
    (hs : RingHom.ker (algebraMap Q R) ≤ Ideal.span (Set.range s))
    (w : Fin c → liftedRelations R s)
    (hw : RingHom.ker (algebraMap Q R) ≤ Ideal.span (Set.range fun j ↦ seqDual s (w j))) :
    Submodule.span Q (Set.range fun j ↦ toH1 R s (w j)) = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨v, rfl⟩ := toH1_surjective s hR x
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun Q).1 (hw v.2)
  refine (Submodule.mem_span_range_iff_exists_fun Q).2 ⟨r,
    (h1QuotientEquiv R s hR hreg hs).injective ?_⟩
  simp only [← map_smul, ← map_sum, h1QuotientEquiv_toH1]
  exact congrArg Submodule.Quotient.mk (Subtype.ext ((seqDual_sum_smul s w r).trans hr))

/-- If the classes of the elements $\sum_iw_{ij}s_i$ in $\mathfrak A/\mathfrak M\mathfrak A$ are
independent modulo an ideal `I`, so are the classes of the cycles $\sum_i\bar w_{ij}x_i$ in
$H_1(E)$. -/
theorem mem_of_sum_smul_toH1_eq_zero (hR : Function.Surjective (algebraMap Q R))
    (hreg : IsH1Regular s) (hs : RingHom.ker (algebraMap Q R) ≤ Ideal.span (Set.range s))
    (w : Fin c → liftedRelations R s) {I : Ideal Q}
    (hw : ∀ r : Fin c → Q, ∑ j, r j * seqDual s (w j) ∈
      Ideal.span (Set.range s) * RingHom.ker (algebraMap Q R) → ∀ j, r j ∈ I)
    (r : Fin c → Q) (hr : ∑ j, r j • toH1 R s (w j) = 0) (j : Fin c) : r j ∈ I := by
  refine hw r ?_ j
  have h := congrArg (h1QuotientEquiv R s hR hreg hs) hr
  simp only [← map_smul, ← map_sum, h1QuotientEquiv_toH1, map_zero] at h
  rw [← seqDual_sum_smul]
  exact (Submodule.mem_smul_top_iff _ _ _).1 ((Submodule.Quotient.mk_eq_zero _).1 h)

/-- Let $Q\to R'\to R$ be surjections, `Q` and `R` local, and let the classes of the cycles
$\sum_ia_{ij}x_i$ of $E'$ be independent in $H_1(E')$ modulo the maximal ideal of `Q`.  If the map
$H_1(E')\to H_1(E)$ is injective, their images in $H_1(E)$ are independent: the relations
$(a_{1j},\dots,a_{ej})$ among the images of `s` in `R` are linearly independent modulo the trivial
relations.

This is the step of the proof of the theorem of [Gul71]: "Since the map
$\mathfrak A'\otimes k\to\mathfrak A\otimes k$ is injective, the images of $s_1,\dots,s_c$ in
$H_1(E)$ can be extended to a basis for $H_1(E)$." -/
theorem mem_maximalIdeal_of_sum_mem_relSpan [IsLocalRing Q] [IsLocalRing R]
    (hR : Function.Surjective (algebraMap Q R)) (w : Fin c → liftedRelations R' s)
    (hw : ∀ r : Fin c → Q, ∑ j, r j • toH1 R' s (w j) = 0 → ∀ j, r j ∈ maximalIdeal Q)
    (hinj : Function.Injective (h1Map R' R s))
    (r : Fin c → R) (hr : (fun i ↦ ∑ j, r j * algebraMap Q R ((w j).1 i)) ∈
      relSpan (algebraMap Q R ∘ s)) (j : Fin c) : r j ∈ maximalIdeal R := by
  obtain ⟨r, rfl⟩ : ∃ r' : Fin c → Q, algebraMap Q R ∘ r' = r :=
    ⟨fun j ↦ (hR (r j)).choose, funext fun j ↦ (hR (r j)).choose_spec⟩
  rw [← map_maximalIdeal_of_surjective _ hR]
  refine Ideal.mem_map_of_mem _ (hw r (hinj ?_) j)
  simp only [map_sum, map_smul, h1Map_toH1, map_zero]
  simp only [← map_smul, ← map_sum]
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  have h : algebraMap Q R ∘ (∑ j, r j • (⟨w j, ker_algebraMap_le Q R' R (w j).2⟩ :
      liftedRelations R s) : liftedRelations R s).1 =
      fun i ↦ ∑ j, (algebraMap Q R ∘ r) j * algebraMap Q R ((w j).1 i) := by
    funext i
    simp [Finset.sum_apply]
  exact (congrArg (· ∈ relSpan (algebraMap Q R ∘ s)) h).mpr hr

end Basis

end Koszul
