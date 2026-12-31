/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/IdealSheafFromAffineFamily.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.Schemes.QuasiCoherent.FiniteTypeIdealSheaf

/-!
# Quasi-coherent ideal sheaves from ideals on a family of affine opens

Let `X` be a scheme and `S` a family of affine opens that covers `X` and is closed under passing to
standard opens. Let `J U ⊆ Γ(X, U)` be ideals, for `U` in the family, such that `J V` is generated
by the restriction of `J U` for `V ≤ U`. Then there is a quasi-coherent sheaf of ideals on `X` with
ideal `J U` over every member `U` of the family.

## Main definitions

* `AlgebraicGeometry.Scheme.IdealSheafData.ofAffineFamilyIdeal`: the ideal over an arbitrary affine
  open `W`: the sections whose restriction to every member `V ≤ W` lies in `J V`.
* `AlgebraicGeometry.Scheme.IdealSheafData.ofAffineFamily`: the sheaf of ideals.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.ideal_ofAffineFamily`: its ideal over a member `U` of the
  family is `J U`.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

/-- Restricting a section in two steps is restricting it along the composite inclusion. -/
private lemma presheaf_map_homOfLE_apply {U V W : X.Opens} (h₁ : V ≤ U) (h₂ : W ≤ V)
    (a : Γ(X, U)) :
    (X.presheaf.map (homOfLE h₂).op).hom ((X.presheaf.map (homOfLE h₁).op).hom a) =
      (X.presheaf.map (homOfLE (h₂.trans h₁)).op).hom a :=
  congr($(X.presheaf.map_comp (homOfLE h₁).op (homOfLE h₂).op).hom a).symm

/-- Membership of a section restricted in two steps is membership of the section restricted along
the composite inclusion. -/
private lemma presheaf_map_homOfLE_mem_iff {U V W : X.Opens} (h₁ : V ≤ U) (h₂ : W ≤ V)
    (K : Ideal Γ(X, W)) (a : Γ(X, U)) :
    (X.presheaf.map (homOfLE h₂).op).hom ((X.presheaf.map (homOfLE h₁).op).hom a) ∈ K ↔
      (X.presheaf.map (homOfLE (h₂.trans h₁)).op).hom a ∈ K := by
  rw [presheaf_map_homOfLE_apply]

variable (S : X.affineOpens → Prop) (J : ∀ U : X.affineOpens, Ideal Γ(X, U))

/-- For an affine open `W`, the ideal of the sections over `W` whose restriction to every member
`V ≤ W` of the family lies in `J V`. -/
def ofAffineFamilyIdeal (W : X.affineOpens) : Ideal Γ(X, W) :=
  ⨅ (V : X.affineOpens) (_ : S V) (h : V ≤ W), (J V).comap (X.presheaf.map (homOfLE h).op).hom

/-- A section lies in `ofAffineFamilyIdeal S J W` if and only if its restriction to every member
`V ≤ W` of the family lies in `J V`. -/
theorem mem_ofAffineFamilyIdeal {W : X.affineOpens} {a : Γ(X, W)} :
    a ∈ ofAffineFamilyIdeal S J W ↔
      ∀ (V : X.affineOpens), S V → ∀ h : V ≤ W, (X.presheaf.map (homOfLE h).op).hom a ∈ J V := by
  simp only [ofAffineFamilyIdeal, Submodule.mem_iInf, Ideal.mem_comap]

/-- If the restriction of a section `b` over a member `V` to `D(g)` lies in `J (D(g))`, some power
of `g` times `b` lies in `J V`. -/
private lemma exists_pow_mul_mem_of_restrict_mem
    (hbasic : ∀ (U : X.affineOpens) (f : Γ(X, U)), S U → S (X.affineBasicOpen f))
    (hcompat : ∀ (U V : X.affineOpens) (h : V ≤ U), S U → S V →
      (J U).map (X.presheaf.map (homOfLE h).op).hom = J V)
    {V : X.affineOpens} (hV : S V) (g b : Γ(X, V))
    (hg : (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom b ∈ J (X.affineBasicOpen g)) :
    ∃ n : ℕ, g ^ n * b ∈ J V := by
  have hloc := V.2.isLocalization_basicOpen g
  have hmem : algebraMap Γ(X, V) Γ(X, X.basicOpen g) b ∈
      (J V).map (algebraMap Γ(X, V) Γ(X, X.basicOpen g)) := by
    rw [show (J V).map (algebraMap Γ(X, V) Γ(X, X.basicOpen g)) = J (X.affineBasicOpen g) from
      hcompat V (X.affineBasicOpen g) (X.affineBasicOpen_le g) hV (hbasic V g hV)]
    exact hg
  obtain ⟨_, ⟨n, rfl⟩, hm⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers g) _ (J V) b).mp hmem
  exact ⟨n, hm⟩

/-- Let `b` be a section over a member `V` of the family. If every point of `V` lies in some `D(g)`
such that the restriction of `b` to `D(g)` lies in `J (D(g))`, then `b` lies in `J V`. -/
theorem mem_of_forall_mem_basicOpen
    (hbasic : ∀ (U : X.affineOpens) (f : Γ(X, U)), S U → S (X.affineBasicOpen f))
    (hcompat : ∀ (U V : X.affineOpens) (h : V ≤ U), S U → S V →
      (J U).map (X.presheaf.map (homOfLE h).op).hom = J V)
    {V : X.affineOpens} (hV : S V) (b : Γ(X, V))
    (H : ∀ x ∈ V.1, ∃ g : Γ(X, V), x ∈ X.basicOpen g ∧
      (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom b ∈ J (X.affineBasicOpen g)) :
    b ∈ J V := by
  let s : Set Γ(X, V) :=
    {g | (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom b ∈ J (X.affineBasicOpen g)}
  have hs : Ideal.span s = ⊤ := by
    rw [← V.2.self_le_iSup_basicOpen_iff]
    intro x hx
    obtain ⟨g, hxg, hg⟩ := H x hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨g, hg⟩, hxg⟩
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem (J V) s hs b fun ⟨g, hg⟩ ↦ ?_
  obtain ⟨n, hn⟩ := exists_pow_mul_mem_of_restrict_mem S J hbasic hcompat hV g b hg
  exact ⟨n, by simpa only [smul_eq_mul] using hn⟩

/-- The functions `g` on an affine open such that `D(g)` belongs to the family generate the unit
ideal. -/
private lemma span_affineBasicOpen_mem_eq_top
    (hcover : ∀ x : X, ∃ U : X.affineOpens, S U ∧ x ∈ (U : X.Opens))
    (hbasic : ∀ (U : X.affineOpens) (f : Γ(X, U)), S U → S (X.affineBasicOpen f))
    (W : X.affineOpens) : Ideal.span {g : Γ(X, W) | S (X.affineBasicOpen g)} = ⊤ := by
  rw [← W.2.self_le_iSup_basicOpen_iff]
  intro x hx
  obtain ⟨U, hU, hxU⟩ := hcover x
  obtain ⟨f', g', e, hx'⟩ := exists_basicOpen_le_affine_inter W.2 U.2 x ⟨hx, hxU⟩
  have he : X.affineBasicOpen f' = X.affineBasicOpen g' := Subtype.ext e
  exact TopologicalSpace.Opens.mem_iSup.mpr
    ⟨⟨f', show S (X.affineBasicOpen f') from he ▸ hbasic U g' hU⟩, hx'⟩

/-- If the restriction of a section `a` over an affine open to `D(f)` lies in
`ofAffineFamilyIdeal S J` and `D(g)` belongs to the family, some power of `f` times `a` restricts
into `J (D(g))`. -/
private lemma exists_pow_mul_restrict_mem
    (hbasic : ∀ (U : X.affineOpens) (f : Γ(X, U)), S U → S (X.affineBasicOpen f))
    (hcompat : ∀ (U V : X.affineOpens) (h : V ≤ U), S U → S V →
      (J U).map (X.presheaf.map (homOfLE h).op).hom = J V)
    {W : X.affineOpens} {f a g : Γ(X, W)}
    (ha : (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom a ∈
      ofAffineFamilyIdeal S J (X.affineBasicOpen f)) (hSg : S (X.affineBasicOpen g)) :
    ∃ n : ℕ, (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom (f ^ n * a) ∈
      J (X.affineBasicOpen g) := by
  replace ha := (mem_ofAffineFamilyIdeal S J).mp ha
  set ρ := (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom with hρ
  have hSf : S (X.affineBasicOpen (U := X.affineBasicOpen g) (ρ f)) :=
    hbasic (X.affineBasicOpen g) (ρ f) hSg
  have hle : X.affineBasicOpen (U := X.affineBasicOpen g) (ρ f) ≤ X.affineBasicOpen f := by
    change X.basicOpen (ρ f) ≤ X.basicOpen f
    rw [hρ, Scheme.basicOpen_res]
    exact inf_le_right
  have h1 := ha _ hSf hle
  replace h1 := (presheaf_map_homOfLE_mem_iff _ _ _ _).mp h1
  obtain ⟨n, hn⟩ := exists_pow_mul_mem_of_restrict_mem S J hbasic hcompat hSg (ρ f) (ρ a)
    ((presheaf_map_homOfLE_mem_iff _ _ _ _).mpr h1)
  exact ⟨n, by rwa [map_mul, map_pow]⟩

/-- If the restriction of a section `a` over an affine open `W` to `D(f)` lies in
`ofAffineFamilyIdeal S J`, some power of `f` times `a` lies in `ofAffineFamilyIdeal S J W`. -/
theorem exists_pow_mul_mem_ofAffineFamilyIdeal
    (hcover : ∀ x : X, ∃ U : X.affineOpens, S U ∧ x ∈ (U : X.Opens))
    (hbasic : ∀ (U : X.affineOpens) (f : Γ(X, U)), S U → S (X.affineBasicOpen f))
    (hcompat : ∀ (U V : X.affineOpens) (h : V ≤ U), S U → S V →
      (J U).map (X.presheaf.map (homOfLE h).op).hom = J V)
    (W : X.affineOpens) (f a : Γ(X, W))
    (ha : (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom a ∈
      ofAffineFamilyIdeal S J (X.affineBasicOpen f)) :
    ∃ m : ℕ, f ^ m * a ∈ ofAffineFamilyIdeal S J W := by
  classical
  obtain ⟨t, hts, ht⟩ := (Ideal.span_eq_top_iff_finite _).mp
    (span_affineBasicOpen_mem_eq_top S hcover hbasic W)
  have key (g) (hg : g ∈ t) := exists_pow_mul_restrict_mem S J hbasic hcompat ha (hts hg)
  choose! n hn using key
  refine ⟨∑ g ∈ t, n g, (mem_ofAffineFamilyIdeal S J).mpr fun V hV hVW ↦ ?_⟩
  refine mem_of_forall_mem_basicOpen S J hbasic hcompat hV _ fun x hx ↦ ?_
  have hxW : x ∈ W.1 := hVW hx
  obtain ⟨⟨g, hgt⟩, hxg⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((W.2.self_le_iSup_basicOpen_iff (s := (t : Set Γ(X, W)))).mpr ht hxW)
  obtain ⟨h, hh, hxh⟩ := V.2.exists_basicOpen_le (V := X.basicOpen g) ⟨x, hxg⟩ hx
  refine ⟨h, hxh, ?_⟩
  have hSg : S (X.affineBasicOpen g) := hts hgt
  have hSh : S (X.affineBasicOpen h) := hbasic V h hV
  refine (presheaf_map_homOfLE_mem_iff hVW (X.basicOpen_le h) _ _).mpr ?_
  refine (presheaf_map_homOfLE_mem_iff (X.basicOpen_le g) hh _ _).mp ?_
  have hle : n g ≤ ∑ g ∈ t, n g := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hgt
  have hmem : (X.presheaf.map (homOfLE (X.affineBasicOpen_le g)).op).hom
      ((f ^ ∑ g ∈ t, n g) * a) ∈ J (X.affineBasicOpen g) := by
    rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, map_mul]
    exact Ideal.mul_mem_left _ _ (hn g hgt)
  have hh' : X.affineBasicOpen h ≤ X.affineBasicOpen g := hh
  have hmap := Ideal.mem_map_of_mem (X.presheaf.map (homOfLE hh').op).hom hmem
  exact (hcompat (X.affineBasicOpen g) (X.affineBasicOpen h) hh' hSg hSh).le hmap

/-- The quasi-coherent sheaf of ideals given by ideals on a family of affine opens that covers `X`
and is closed under passing to standard opens, compatible with restriction. -/
def ofAffineFamily
    (hcover : ∀ x : X, ∃ U : X.affineOpens, S U ∧ x ∈ (U : X.Opens))
    (hbasic : ∀ (U : X.affineOpens) (f : Γ(X, U)), S U → S (X.affineBasicOpen f))
    (hcompat : ∀ (U V : X.affineOpens) (h : V ≤ U), S U → S V →
      (J U).map (X.presheaf.map (homOfLE h).op).hom = J V) :
    X.IdealSheafData where
  ideal := ofAffineFamilyIdeal S J
  map_ideal_basicOpen W f := by
    apply le_antisymm
    · refine Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_
      refine Ideal.mem_comap.mpr ((mem_ofAffineFamilyIdeal S J).mpr fun V hV hVf ↦ ?_)
      exact (presheaf_map_homOfLE_mem_iff _ _ _ _).mpr
        ((mem_ofAffineFamilyIdeal S J).mp ha V hV _)
    · intro b hb
      have hloc := W.2.isLocalization_basicOpen f
      obtain ⟨⟨a, _, n, rfl⟩, hab⟩ := IsLocalization.surj (Submonoid.powers f) b
      have hab' : b * (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom (f ^ n) =
          (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom a := hab
      have ha : (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom a ∈
          ofAffineFamilyIdeal S J (X.affineBasicOpen f) := by
        rw [← hab', mul_comm]
        exact Ideal.mul_mem_left _ _ hb
      obtain ⟨m, hm⟩ := exists_pow_mul_mem_ofAffineFamilyIdeal S J hcover hbasic hcompat W f a ha
      have hu : IsUnit ((X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom (f ^ (m + n))) :=
        IsLocalization.map_units Γ(X, X.basicOpen f)
          (⟨f ^ (m + n), m + n, rfl⟩ : Submonoid.powers f)
      refine (Ideal.mul_unit_mem_iff_mem _ hu).mp ?_
      have e : b * (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom (f ^ (m + n)) =
          (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom (f ^ m * a) := by
        simp only [pow_add, map_mul]
        rw [← hab']
        ring
      rw [e]
      exact Ideal.mem_map_of_mem _ hm

variable (hcover : ∀ x : X, ∃ U : X.affineOpens, S U ∧ x ∈ (U : X.Opens))
    (hbasic : ∀ (U : X.affineOpens) (f : Γ(X, U)), S U → S (X.affineBasicOpen f))
    (hcompat : ∀ (U V : X.affineOpens) (h : V ≤ U), S U → S V →
      (J U).map (X.presheaf.map (homOfLE h).op).hom = J V)

/-- The ideal of `ofAffineFamily` over an affine open is `ofAffineFamilyIdeal`. -/
theorem ideal_ofAffineFamily_eq (W : X.affineOpens) :
    (ofAffineFamily S J hcover hbasic hcompat).ideal W = ofAffineFamilyIdeal S J W :=
  rfl

/-- The ideal of `ofAffineFamily` over a member `U` of the family is `J U`. -/
theorem ideal_ofAffineFamily {U : X.affineOpens} (hU : S U) :
    (ofAffineFamily S J hcover hbasic hcompat).ideal U = J U := by
  rw [ideal_ofAffineFamily_eq]
  apply le_antisymm
  · intro a ha
    have h := (mem_ofAffineFamilyIdeal S J).mp ha U hU le_rfl
    have e : (X.presheaf.map (homOfLE (le_refl U.1)).op).hom a = a := by simp
    exact (congrArg (· ∈ J U) e).mp h
  · intro a ha
    refine (mem_ofAffineFamilyIdeal S J).mpr fun V hV hVU ↦ ?_
    rw [← hcompat U V hVU hU hV]
    exact Ideal.mem_map_of_mem _ ha

end AlgebraicGeometry.Scheme.IdealSheafData
