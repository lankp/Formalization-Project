/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Henselian/EtaleLifting/IndEtale.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Ind
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Etale.Finite
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.Unramified.LocalStructure
public import Preliminaries.CommutativeAlgebra.Henselian.UnramifiedAlgHomExt

/-!
# Lifting maps of residue fields to a henselian local ring

Let `S` be a henselian local `R`-algebra.

## Main results

* `DCAG.Henselian.EtaleLifting.algHom`, `algHom_spec`, `algHom_unique`: for an ind-étale `R`-algebra
  `A`, a prime `q` of `A` and a map `κ(q) → κ(S)` over `R` there is a unique map `A → S` that
  induces it.
* `HenselianLocalRing.existsUnique_algHom_residue_of_etale`: a map from an étale `R`-algebra to the
  residue field of `S` lifts uniquely to `S`; `existsUnique_algHom_residue_of_ind_etale` is the
  same for ind-étale algebras.

## References

* [Stacks Project, Tag 08HR](https://stacks.math.columbia.edu/tag/08HR)
-/

@[expose] public section

open CategoryTheory Limits IsLocalRing
open scoped TensorProduct

universe u v w

namespace DCAG.Henselian.EtaleLifting

variable {R A : Type u} {S : Type v} [CommRing R] [CommRing S] [CommRing A]
variable [Algebra R S] [Algebra R A]

/-- The canonical map `κ(p) → S/m_S` induced by `R → S`, where `p = R ∩ m_S` is the contraction of
`m_S` along `R → S`.  It is well defined precisely because `p = m_S.comap (R → S)`. -/
noncomputable def residueFieldMapBase [IsLocalRing S] (p : Ideal R) [p.IsPrime]
    (hp : p = (maximalIdeal S).comap (algebraMap R S)) :
    p.ResidueField →+* ResidueField S :=
  Ideal.ResidueField.lift p ((residue S).comp (algebraMap R S))
    (by
      intro a ha
      rw [hp] at ha
      simp only [RingHom.mem_ker, RingHom.comp_apply]
      exact (residue_eq_zero_iff _).mpr ha)
    (by
      intro r hr
      simp only [Submonoid.mem_comap, RingHom.comp_apply, IsUnit.mem_submonoid_iff]
      have hrp : r ∉ p := hr
      have hr' : algebraMap R S r ∉ maximalIdeal S := by
        intro hmem
        exact hrp (by rw [hp]; exact hmem)
      have : residue S (algebraMap R S r) ≠ 0 :=
        (residue_ne_zero_iff_isUnit _).mpr ((notMem_maximalIdeal).mp hr')
      exact isUnit_iff_ne_zero.mpr this)

/-- `residueFieldMapBase` is the residue map of `S`, read along `R → S`: the class of `r : R` in
`κ(p)` goes to the class of `φ r` in `S/m_S`. -/
@[simp]
lemma residueFieldMapBase_algebraMap [IsLocalRing S] (p : Ideal R) [p.IsPrime]
    (hp : p = (maximalIdeal S).comap (algebraMap R S)) (r : R) :
    residueFieldMapBase p hp (algebraMap R p.ResidueField r) = residue S (algebraMap R S r) :=
  Ideal.ResidueField.lift_algebraMap _ _ _ _ r

/-- The canonical map `κ(p) → κ(q)` induced by `R → A`, where `q` lies over `p` (i.e.
`p = q.comap (R → A)`). -/
noncomputable def residueFieldMapFib {R : Type u} {A : Type v}
    [CommRing R] [CommRing A] [Algebra R A]
    (p : Ideal R) [p.IsPrime] (q : Ideal A) [q.IsPrime]
    (hpq : p = q.comap (algebraMap R A)) :
    p.ResidueField →+* q.ResidueField :=
  Ideal.ResidueField.map p q (algebraMap R A) hpq

/-- `residueFieldMapFib` is the canonical map `A → κ(q)`, read along `R → A`: the class of `r : R`
in `κ(p)` goes to the class of its image in `κ(q)`. -/
@[simp]
lemma residueFieldMapFib_algebraMap {R : Type u} {A : Type v}
    [CommRing R] [CommRing A] [Algebra R A]
    (p : Ideal R) [p.IsPrime] (q : Ideal A) [q.IsPrime]
    (hpq : p = q.comap (algebraMap R A)) (r : R) :
    residueFieldMapFib p q hpq (algebraMap R p.ResidueField r)
      = algebraMap A q.ResidueField (algebraMap R A r) :=
  Ideal.ResidueField.map_algebraMap _ _ _ _ r

/-- The residue field map `κ(q) → S/m_S` induced by an `R`-algebra (or ring) homomorphism
`f : A → S` satisfying `q = f⁻¹(m_S)`. We package the defining property as the commuting
square `τ ∘ (A → κ(q)) = (S → S/m_S) ∘ f`, which is the meaning of "`f mod q = τ`". -/
def InducesResidueMap {A : Type u} {S : Type v} [CommRing A] [CommRing S]
    [IsLocalRing S] (q : Ideal A) [q.IsPrime] (f : A →+* S)
    (τ : q.ResidueField →+* ResidueField S) : Prop :=
  τ.comp (algebraMap A q.ResidueField) = (residue S).comp f

private lemma ideal_eq_comap_of_inducesResidueMap {A : Type u} {S : Type v}
    [CommRing A] [CommRing S] [IsLocalRing S] (q : Ideal A) [q.IsPrime]
    (g : A →+* S) (τ : q.ResidueField →+* ResidueField S)
    (h : InducesResidueMap q g τ) : q = (maximalIdeal S).comap g := by
  calc q = RingHom.ker (algebraMap A q.ResidueField) :=
          (Ideal.ker_algebraMap_residueField q).symm
    _ = RingHom.ker (τ.comp (algebraMap A q.ResidueField)) :=
        (RingHom.ker_comp_of_injective _ τ.injective).symm
    _ = RingHom.ker ((residue S).comp g) := by rw [h]
    _ = (RingHom.ker (residue S)).comap g := (RingHom.comap_ker _ _).symm
    _ = (maximalIdeal S).comap g := by rw [IsLocalRing.ker_residue]

/-- A residue datum `τ` over `κ(p)` makes `τ ∘ (A → κ(q))` into an `R`-algebra map `A → κ(S)`. -/
private lemma exists_algHom_eq_comp_residueField {R : Type u} {A : Type v} {S : Type w}
    [CommRing R] [CommRing A] [CommRing S] [Algebra R A] [Algebra R S] [IsLocalRing S]
    (p : Ideal R) [p.IsPrime] (hp : p = (maximalIdeal S).comap (algebraMap R S))
    (q : Ideal A) [q.IsPrime] (hpq : p = q.comap (algebraMap R A))
    (τ : q.ResidueField →+* ResidueField S)
    (hτ : τ.comp (residueFieldMapFib p q hpq) = residueFieldMapBase p hp) :
    ∃ ψ : A →ₐ[R] ResidueField S,
      (ψ : A →+* ResidueField S) = τ.comp (algebraMap A q.ResidueField) := by
  refine ⟨AlgHom.mk' (τ.comp (algebraMap A q.ResidueField)) fun c x ↦ ?_, rfl⟩
  rw [Algebra.smul_def, Algebra.smul_def]
  simp only [RingHom.comp_apply, map_mul]
  congr 1
  change τ (algebraMap A q.ResidueField (algebraMap R A c)) = algebraMap R (ResidueField S) c
  rw [← residueFieldMapFib_algebraMap p q hpq c, ← RingHom.comp_apply, hτ,
    residueFieldMapBase_algebraMap, IsScalarTower.algebraMap_apply R S (ResidueField S) c,
    ResidueField.algebraMap_eq]

/-- Let `S` be a henselian local ring and let `C` be an étale `S`-algebra. Every map of `S`-algebras
`C → κ(S)` lifts uniquely to `C → S`. -/
private theorem existsUnique_algHom_residue_of_etale_self (S : Type v) [CommRing S]
    [HenselianLocalRing S] {C : Type w} [CommRing C] [Algebra S C] [Algebra.Etale S C]
    (φ : C →ₐ[S] ResidueField S) : ∃! σ : C →ₐ[S] S, ∀ c, residue S (σ c) = φ c := by
  refine existsUnique_of_exists_of_unique ?_ fun σ τ hσ hτ ↦
    FiniteEtaleEquivalence.algHom_ext_of_le_jacobson S
      (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge fun c ↦ (hσ c).trans (hτ c).symm
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime _
  obtain ⟨h, hh, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := S) (RingHom.ker φ)
  obtain ⟨pres⟩ := hstd.nonempty_standardEtalePresentation
  let ℓ : C →ₐ[S] Localization.Away h := IsScalarTower.toAlgHom S C _
  have hunit : ∀ y : Submonoid.powers h, IsUnit (φ y) := by
    rintro ⟨-, n, rfl⟩
    simpa using (IsUnit.mk0 _ hh).pow n
  let φh : Localization.Away h →ₐ[S] ResidueField S :=
    IsLocalization.liftAlgHom (M := Submonoid.powers h) hunit
  -- the coordinate of `φh` is a simple root of `f`, and lifts to a root `x` in `S`
  have hmap := pres.hasMap.map φh
  have hlift := (HenselianLocalRing.TFAE S).out 1 2
  obtain ⟨x, hx, hxres⟩ := hlift.mp ‹_› pres.P.f pres.P.monic_f (φh pres.x)
    hmap.1 hmap.isUnit_derivative_f.ne_zero
  have hxmap : pres.P.HasMap x := by
    refine ⟨by simpa [Polynomial.coe_aeval_eq_eval] using hx, isUnit_of_map_unit (residue S) _ ?_⟩
    have := hmap.2
    rwa [← hxres, ← ResidueField.algebraMap_eq, Polynomial.aeval_algebraMap_apply] at this
  let σ : Localization.Away h →ₐ[S] S := (pres.P.lift x hxmap).comp pres.equivRing.toAlgHom
  have hσ : (IsScalarTower.toAlgHom S S (ResidueField S)).comp σ = φh :=
    pres.hom_ext (by simpa [σ] using hxres)
  refine ⟨σ.comp ℓ, fun c ↦ (DFunLike.congr_fun hσ (ℓ c)).trans ?_⟩
  exact IsLocalization.lift_eq _ c

/-- Let `S` be a henselian local `R`-algebra and `A` an étale `R`-algebra. Every map of `R`-algebras
`A → κ(S)` lifts uniquely to `A → S`. See also [EGA, IV 18.6.2], [SGA, 4 VIII 4.1]. -/
theorem _root_.HenselianLocalRing.existsUnique_algHom_residue_of_etale {R : Type u} {A : Type w}
    {S : Type v} [CommRing R] [CommRing A] [CommRing S] [Algebra R A] [Algebra R S]
    [Algebra.Etale R A] [HenselianLocalRing S] (ψ : A →ₐ[R] ResidueField S) :
    ∃! f : A →ₐ[R] S, ∀ a, residue S (f a) = ψ a := by
  obtain ⟨σ, hσ, huniq⟩ :=
    existsUnique_algHom_residue_of_etale_self S (AlgHom.liftEquiv R S A _ ψ)
  refine ⟨(AlgHom.liftEquiv R S A S).symm σ, fun a ↦ ?_, fun f hf ↦ ?_⟩
  · simpa using hσ (1 ⊗ₜ[R] a)
  · refine ((AlgHom.liftEquiv R S A S).symm_apply_eq.mpr (huniq _ fun c ↦ ?_).symm).symm
    have : (IsScalarTower.toAlgHom S S (ResidueField S)).comp (AlgHom.liftEquiv R S A S f) =
        AlgHom.liftEquiv R S A _ ψ := by
      ext a
      simpa using hf a
    exact DFunLike.congr_fun this c

/-- Two maps of `R`-algebras from a colimit in `CommAlgCat R` that agree on the stages are equal,
for a target in any universe. -/
private lemma algHom_eq_of_comp_ι_eq {R : Type u} {A J : Type v}
    [CommRing R] [CommRing A] [Algebra R A] [SmallCategory J]
    (pres : ColimitPresentation J (CommAlgCat.of R A))
    {T : Type w} [CommRing T] [Algebra R T] (g₁ g₂ : A →ₐ[R] T)
    (h : ∀ j, g₁.comp (pres.ι.app j).hom = g₂.comp (pres.ι.app j).hom) :
    g₁ = g₂ := by
  set E := AlgHom.equalizer g₁ g₂ with hE
  have hmem : ∀ (j : J) (x : pres.diag.obj j), (pres.ι.app j).hom x ∈ E := fun j x ↦
    congrFun (congrArg DFunLike.coe (h j)) x
  let c : Cocone pres.diag :=
    { pt := CommAlgCat.of R E
      ι :=
        { app := fun j ↦ CommAlgCat.ofHom (((pres.ι.app j).hom).codRestrict E (hmem j))
          naturality := fun j k φ ↦ by
            apply CommAlgCat.hom_ext
            ext x
            exact Subtype.ext (by simp) } }
  have hretr : ∀ a : A, ((pres.isColimit.desc c).hom a : A) = a := by
    have hid : pres.isColimit.desc c ≫ CommAlgCat.ofHom E.val = 𝟙 _ := by
      apply pres.isColimit.hom_ext
      intro j
      rw [← Category.assoc, pres.isColimit.fac, Category.comp_id]
      apply CommAlgCat.hom_ext
      rfl
    intro a
    exact congrFun (congrArg DFunLike.coe (congrArg CommAlgCat.Hom.hom hid)) a
  ext a
  have hm : ((pres.isColimit.desc c).hom a : A) ∈ E := ((pres.isColimit.desc c).hom a).2
  rwa [hretr a] at hm

/-- A compatible family of maps of `R`-algebras from the stages of a colimit in `CommAlgCat R` comes
from a map on the colimit, for a target in any universe. -/
private lemma exists_algHom_comp_ι_eq {R : Type u} {A J : Type (max u v)}
    [CommRing R] [CommRing A] [Algebra R A] [SmallCategory J]
    (pres : ColimitPresentation J (CommAlgCat.of R A))
    {T : Type w} [CommRing T] [Algebra R T] (g : ∀ j, pres.diag.obj j →ₐ[R] T)
    (hg : ∀ {j k : J} (φ : j ⟶ k), (g k).comp (pres.diag.map φ).hom = g j) :
    ∃ f : A →ₐ[R] T, ∀ j, f.comp (pres.ι.app j).hom = g j := by
  set β : MvPolynomial (Σ j, pres.diag.obj j) R →ₐ[R] T :=
    MvPolynomial.aeval (fun p ↦ g p.1 p.2) with hβ
  set e := Ideal.quotientKerEquivRange β with he
  set emb := β.range.val.comp e.toAlgHom with hemb
  have hembinj : Function.Injective emb := by
    rw [hemb]; exact Subtype.val_injective.comp e.injective
  have hrange : ∀ (j : J) (x : pres.diag.obj j), g j x ∈ β.range := fun j x ↦
    ⟨MvPolynomial.X ⟨j, x⟩, by simp [hβ]⟩
  set g₀ : ∀ j, pres.diag.obj j →ₐ[R] _ := fun j ↦
    e.symm.toAlgHom.comp ((g j).codRestrict β.range (hrange j)) with hg₀
  have hembg : ∀ j, emb.comp (g₀ j) = g j := by
    intro j; ext x; simp [hemb, hg₀]
  let c : Cocone pres.diag :=
    { pt := CommAlgCat.of R _
      ι :=
        { app := fun j ↦ CommAlgCat.ofHom (g₀ j)
          naturality := fun j k φ ↦ by
            apply CommAlgCat.hom_ext
            simp only [CommAlgCat.hom_comp, CommAlgCat.hom_ofHom, Functor.const_obj_obj,
              Functor.const_obj_map, Category.comp_id]
            refine AlgHom.ext fun x ↦ hembinj ?_
            change emb ((g₀ k) ((pres.diag.map φ).hom x)) = emb ((g₀ j) x)
            rw [← AlgHom.comp_apply emb (g₀ k), ← AlgHom.comp_apply emb (g₀ j),
              hembg k, hembg j]
            exact congrFun (congrArg DFunLike.coe (hg φ)) x } }
  refine ⟨emb.comp (pres.isColimit.desc c).hom, fun j ↦ ?_⟩
  rw [AlgHom.comp_assoc, show (pres.isColimit.desc c).hom.comp (pres.ι.app j).hom = g₀ j from
    congrArg CommAlgCat.Hom.hom (pres.isColimit.fac c j), hembg j]

/-- Let `S` be a henselian local `R`-algebra and `A` an ind-étale `R`-algebra. Every map of
`R`-algebras `A → κ(S)` lifts uniquely to `A → S`. -/
theorem _root_.HenselianLocalRing.existsUnique_algHom_residue_of_ind_etale
    {R : Type u} {A : Type v} {S : Type w} [CommRing R] [CommRing A] [CommRing S] [Algebra R A]
    [Algebra R S] [HenselianLocalRing S]
    (hA : (CommAlgCat.etale.{max u v} R).ind.{max u v} (CommAlgCat.of R (ULift.{u} A)))
    (ψ : A →ₐ[R] ResidueField S) : ∃! f : A →ₐ[R] S, ∀ a, residue S (f a) = ψ a := by
  obtain ⟨J, _, _, pres, hetale⟩ := hA
  let e : ULift.{u} A ≃ₐ[R] A := ULift.algEquiv
  let ψ' := ψ.comp e.toAlgHom
  have hstage : ∀ j, ∃! f : pres.diag.obj j →ₐ[R] S,
      ∀ a, residue S (f a) = ψ' ((pres.ι.app j).hom a) := fun j ↦
    have : Algebra.Etale R (pres.diag.obj j) := hetale j
    HenselianLocalRing.existsUnique_algHom_residue_of_etale (ψ'.comp (pres.ι.app j).hom)
  choose f hf huniq using hstage
  have hcompat : ∀ {j k : J} (φ : j ⟶ k), (f k).comp (pres.diag.map φ).hom = f j := fun φ ↦
    huniq _ _ fun a ↦ (hf _ _).trans
      (congrArg ψ' (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (pres.w φ)) a))
  obtain ⟨g, hg⟩ := exists_algHom_comp_ι_eq pres f hcompat
  refine ⟨g.comp e.symm.toAlgHom, fun a ↦ ?_, fun g' hg' ↦ ?_⟩
  · have : (IsScalarTower.toAlgHom R S (ResidueField S)).comp g = ψ' :=
      algHom_eq_of_comp_ι_eq pres _ _ fun j ↦ AlgHom.ext fun x ↦
        (congrArg (residue S) (DFunLike.congr_fun (hg j) x)).trans (hf j x)
    exact DFunLike.congr_fun this (e.symm a)
  · have : g'.comp e.toAlgHom = g := algHom_eq_of_comp_ι_eq pres _ _ fun j ↦
      (huniq j _ fun a ↦ hg' _).trans (hg j).symm
    rw [← this]
    ext a
    simp

/-- Let `S` be a henselian local `R`-algebra, `A` an ind-étale `R`-algebra, `q` a prime of `A` over
`R ∩ 𝔪_S` and `τ : κ(q) → κ(S)` a map over `R`. There is a unique map of `R`-algebras `f : A → S`
with `q = f⁻¹(𝔪_S)` that induces `τ`. -/
private theorem existsUnique_algHom_aux
    {R : Type u} {A : Type v} {S : Type w}
    [CommRing R] [CommRing A] [CommRing S] [Algebra R A] [Algebra R S]
    [HenselianLocalRing S]
    (hA : (CommAlgCat.etale.{max u v} R).ind.{max u v}
      (CommAlgCat.of R (ULift.{u} A)))
    (p : Ideal R) [p.IsPrime]
    (hp : p = (maximalIdeal S).comap (algebraMap R S))
    (q : Ideal A) [q.IsPrime]
    (hpq : p = q.comap (algebraMap R A))
    (τ : q.ResidueField →+* ResidueField S)
    (hτ : τ.comp (residueFieldMapFib p q hpq) = residueFieldMapBase p hp) :
    ∃! f : A →ₐ[R] S,
      q = (maximalIdeal S).comap (f : A →+* S) ∧
      InducesResidueMap q (f : A →+* S) τ := by
  obtain ⟨ψ, hψ⟩ := exists_algHom_eq_comp_residueField p hp q hpq τ hτ
  refine (existsUnique_congr fun f ↦ ⟨fun h ↦ ?_, fun h a ↦ ?_⟩).mp
    (HenselianLocalRing.existsUnique_algHom_residue_of_ind_etale hA ψ)
  · have hind : InducesResidueMap q (f : A →+* S) τ :=
      RingHom.ext fun a ↦ (RingHom.congr_fun hψ a).symm.trans (h a).symm
    exact ⟨ideal_eq_comap_of_inducesResidueMap q _ τ hind, hind⟩
  · exact (RingHom.congr_fun h.2 a).symm.trans (RingHom.congr_fun hψ a).symm

/-- The map of `R`-algebras `f : A → S` from an ind-étale algebra to a henselian local one with
`q = f⁻¹(𝔪_S)` that induces `τ : κ(q) → κ(S)`. -/
@[stacks 08HR, no_expose]
noncomputable def algHom
    {R : Type u} {A : Type v} {S : Type w}
    [CommRing R] [CommRing A] [CommRing S] [Algebra R A] [Algebra R S]
    [HenselianLocalRing S]
    (hA : (CommAlgCat.etale.{max u v} R).ind.{max u v}
      (CommAlgCat.of R (ULift.{u} A)))
    (p : Ideal R) [p.IsPrime]
    (hp : p = (maximalIdeal S).comap (algebraMap R S))
    (q : Ideal A) [q.IsPrime]
    (hpq : p = q.comap (algebraMap R A))
    (τ : q.ResidueField →+* ResidueField S)
    (hτ : τ.comp (residueFieldMapFib p q hpq) = residueFieldMapBase p hp) :
    A →ₐ[R] S :=
  (existsUnique_algHom_aux hA p hp q hpq τ hτ).exists.choose

/-- `algHom` pulls the maximal ideal of `S` back to `q` and induces `τ` on residue fields. -/
@[stacks 08HR "the two defining properties of `algHom`"]
theorem algHom_spec
    {R : Type u} {A : Type v} {S : Type w}
    [CommRing R] [CommRing A] [CommRing S] [Algebra R A] [Algebra R S]
    [HenselianLocalRing S]
    (hA : (CommAlgCat.etale.{max u v} R).ind.{max u v}
      (CommAlgCat.of R (ULift.{u} A)))
    (p : Ideal R) [p.IsPrime]
    (hp : p = (maximalIdeal S).comap (algebraMap R S))
    (q : Ideal A) [q.IsPrime]
    (hpq : p = q.comap (algebraMap R A))
    (τ : q.ResidueField →+* ResidueField S)
    (hτ : τ.comp (residueFieldMapFib p q hpq) = residueFieldMapBase p hp) :
    q = (maximalIdeal S).comap (algHom hA p hp q hpq τ hτ : A →+* S) ∧
      InducesResidueMap q (algHom hA p hp q hpq τ hτ : A →+* S) τ :=
  (existsUnique_algHom_aux hA p hp q hpq τ hτ).exists.choose_spec

/-- `algHom` pulls the maximal ideal of `S` back to `q`. -/
theorem comap_maximalIdeal_algHom
    {R : Type u} {A : Type v} {S : Type w}
    [CommRing R] [CommRing A] [CommRing S] [Algebra R A] [Algebra R S]
    [HenselianLocalRing S]
    (hA : (CommAlgCat.etale.{max u v} R).ind.{max u v}
      (CommAlgCat.of R (ULift.{u} A)))
    (p : Ideal R) [p.IsPrime]
    (hp : p = (maximalIdeal S).comap (algebraMap R S))
    (q : Ideal A) [q.IsPrime]
    (hpq : p = q.comap (algebraMap R A))
    (τ : q.ResidueField →+* ResidueField S)
    (hτ : τ.comp (residueFieldMapFib p q hpq) = residueFieldMapBase p hp) :
    q = (maximalIdeal S).comap (algHom hA p hp q hpq τ hτ : A →+* S) :=
  (algHom_spec hA p hp q hpq τ hτ).1

/-- `algHom` induces the prescribed map `τ` on residue fields. -/
theorem inducesResidueMap_algHom
    {R : Type u} {A : Type v} {S : Type w}
    [CommRing R] [CommRing A] [CommRing S] [Algebra R A] [Algebra R S]
    [HenselianLocalRing S]
    (hA : (CommAlgCat.etale.{max u v} R).ind.{max u v}
      (CommAlgCat.of R (ULift.{u} A)))
    (p : Ideal R) [p.IsPrime]
    (hp : p = (maximalIdeal S).comap (algebraMap R S))
    (q : Ideal A) [q.IsPrime]
    (hpq : p = q.comap (algebraMap R A))
    (τ : q.ResidueField →+* ResidueField S)
    (hτ : τ.comp (residueFieldMapFib p q hpq) = residueFieldMapBase p hp) :
    InducesResidueMap q (algHom hA p hp q hpq τ hτ : A →+* S) τ :=
  (algHom_spec hA p hp q hpq τ hτ).2

/-- `algHom` is the only `R`-algebra map `A → S` pulling `𝔪 S` back to `q` and inducing `τ` on
residue fields. -/
@[stacks 08HR "uniqueness of `algHom`"]
theorem algHom_unique
    {R : Type u} {A : Type v} {S : Type w}
    [CommRing R] [CommRing A] [CommRing S] [Algebra R A] [Algebra R S]
    [HenselianLocalRing S]
    (hA : (CommAlgCat.etale.{max u v} R).ind.{max u v}
      (CommAlgCat.of R (ULift.{u} A)))
    (p : Ideal R) [p.IsPrime]
    (hp : p = (maximalIdeal S).comap (algebraMap R S))
    (q : Ideal A) [q.IsPrime]
    (hpq : p = q.comap (algebraMap R A))
    (τ : q.ResidueField →+* ResidueField S)
    (hτ : τ.comp (residueFieldMapFib p q hpq) = residueFieldMapBase p hp)
    (f : A →ₐ[R] S)
    (hf : q = (maximalIdeal S).comap (f : A →+* S) ∧
      InducesResidueMap q (f : A →+* S) τ) :
    f = algHom hA p hp q hpq τ hτ :=
  (existsUnique_algHom_aux hA p hp q hpq τ hτ).unique hf (algHom_spec hA p hp q hpq τ hτ)

end DCAG.Henselian.EtaleLifting
