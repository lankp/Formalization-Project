/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/SpreadingOut/QuotientSystem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered

public import Preliminaries.CommutativeAlgebra.SpreadingOut.ColimitSystem
public import Preliminaries.CommutativeAlgebra.SpreadingOut.Flat

/-!
# Quotients of a directed system by an ideal of the colimit

Let `(A_λ → B_λ, N_λ)` be a directed system of local homomorphisms of Noetherian local rings and
finite `B_λ`-modules, with colimit `(R → S, M)`, such that `B_μ` is a localization of
`B_λ ⊗_{A_λ} A_μ` at a prime and `N_μ = N_λ ⊗_{B_λ} B_μ` for `λ ≤ μ`. Let `I_λ` be the inverse image
in `A_λ` of a proper ideal `I` of `R`.

## Main results

* `Module.Flat.exists_ge_flat_quotient_of_isColimit`: if `M/IM` is flat over `R/I`, then for every
  `λ` there is `μ ≥ λ` such that `N_μ/I_μ N_μ` is flat over `A_μ/I_μ`.
-/

@[expose] public section

universe u

open CategoryTheory Limits
open scoped TensorProduct

namespace DCAG.SpreadingOut.QuotientSystem

/-! ### The two spellings of `N/IN` -/

/-- For an `A`-algebra `B` and a `B`-module `N`, the submodule `I_A N` generated over `A` by an
ideal `I` of `A` and the submodule `(I B) N` generated over `B` by its image agree; so the two
quotients are the same `A ⧸ I`-module. -/
noncomputable def quotSMulTopEquiv {A B N : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N] (J : Ideal A)
    [Module (A ⧸ J) (N ⧸ ((J.map (algebraMap A B)) • (⊤ : Submodule B N)))]
    [IsScalarTower A (A ⧸ J) (N ⧸ ((J.map (algebraMap A B)) • (⊤ : Submodule B N)))] :
    (N ⧸ ((J.map (algebraMap A B)) • (⊤ : Submodule B N)))
      ≃ₗ[A ⧸ J] (N ⧸ (J • (⊤ : Submodule A N))) :=
  LinearEquiv.extendScalarsOfSurjective (R := A) Ideal.Quotient.mk_surjective
    ((Submodule.Quotient.restrictScalarsEquiv A
        ((J.map (algebraMap A B)) • (⊤ : Submodule B N))).symm ≪≫ₗ
      Submodule.quotEquivOfEq _ _ (by rw [Ideal.smul_restrictScalars]; simp))

/-- Let `N` be a module over an `A`-algebra `B` and `I` an ideal of `A`. Then `N/(IB)N` is flat over
`A/I` if and only if `N/IN` is. -/
theorem flat_quotient_map_smul_top_iff {A B N : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N] (I : Ideal A) :
    (letI : Module (A ⧸ I) (N ⧸ I.map (algebraMap A B) • (⊤ : Submodule B N)) :=
        Module.compHom _ (algebraMap (A ⧸ I) (B ⧸ I.map (algebraMap A B)))
     Module.Flat (A ⧸ I) (N ⧸ I.map (algebraMap A B) • (⊤ : Submodule B N))) ↔
      Module.Flat (A ⧸ I) (N ⧸ I • (⊤ : Submodule A N)) := by
  let _ : Module (A ⧸ I) (N ⧸ I.map (algebraMap A B) • (⊤ : Submodule B N)) :=
    Module.compHom _ (algebraMap (A ⧸ I) (B ⧸ I.map (algebraMap A B)))
  have : IsScalarTower A (A ⧸ I) (N ⧸ I.map (algebraMap A B) • (⊤ : Submodule B N)) := by
    refine .of_algebraMap_smul fun r x ↦ ?_
    induction x using Submodule.Quotient.induction_on with
    | _ z => exact congrArg Submodule.Quotient.mk (algebraMap_smul B r z)
  exact Module.Flat.equiv_iff (quotSMulTopEquiv (A := A) (B := B) (N := N) I)

/-- Let `f : N → P` be the base change of a `B`-module along `B → C`, and let `I ⊆ B` and `J ⊆ C`
be ideals with `IC ⊆ J`. Then the induced map `N/IN → P/JP` is the base change along
`B/I → C/J`. -/
theorem isBaseChange_quotient {B C N P : Type*} [CommRing B] [CommRing C] [Algebra B C]
    [AddCommGroup N] [Module B N] [AddCommGroup P] [Module B P] [Module C P] [IsScalarTower B C P]
    (I : Ideal B) (J : Ideal C) [Algebra (B ⧸ I) (C ⧸ J)] [IsScalarTower B (B ⧸ I) (C ⧸ J)]
    [Module (B ⧸ I) (P ⧸ J • (⊤ : Submodule C P))]
    [IsScalarTower (B ⧸ I) (C ⧸ J) (P ⧸ J • (⊤ : Submodule C P))]
    [IsScalarTower B (B ⧸ I) (P ⧸ J • (⊤ : Submodule C P))]
    {f : N →ₗ[B] P} (hf : IsBaseChange C f)
    (g : (N ⧸ I • (⊤ : Submodule B N)) →ₗ[B ⧸ I] (P ⧸ J • (⊤ : Submodule C P)))
    (hg : ∀ n, g (Submodule.Quotient.mk n) = Submodule.Quotient.mk (f n)) :
    IsBaseChange (C ⧸ J) g := by
  have hcomp : IsBaseChange (C ⧸ J)
      (((J • (⊤ : Submodule C P)).mkQ.restrictScalars B).comp f) :=
    hf.comp (isBaseChange_mkQ_smul_top J)
  refine IsBaseChange.of_comp (isBaseChange_mkQ_smul_top I) ?_
  convert hcomp using 1
  exact LinearMap.ext hg

/-- If `algebraMap R₀ S₀ r • x = r • x` for all `r` and `x`, then `IsScalarTower R₀ S₀ M₀`, with
both actions on `M₀` taken from the `Module` structures. -/
lemma tower_of_algebraMap_smul {R₀ S₀ M₀ : Type*} [CommSemiring R₀] [CommSemiring S₀]
    [AddCommMonoid M₀] [Algebra R₀ S₀] [Module R₀ M₀] [Module S₀ M₀]
    (h : ∀ (r : R₀) (x : M₀), algebraMap R₀ S₀ r • x = r • x) : IsScalarTower R₀ S₀ M₀ :=
  IsScalarTower.of_algebraMap_smul h

/-- The map of pushouts given by surjections `S → S₀` and `R' → R₀'` is surjective. -/
theorem pushout_map_surjective {R S R' R₀ S₀ R₀' : CommRingCat.{u}} (f : R ⟶ S) (g : R ⟶ R')
    (f₀ : R₀ ⟶ S₀) (g₀ : R₀ ⟶ R₀') (pR : R ⟶ R₀) (pS : S ⟶ S₀) (pR' : R' ⟶ R₀')
    (hf : f ≫ pS = pR ≫ f₀) (hg : g ≫ pR' = pR ≫ g₀) (hS : Function.Surjective pS)
    (hR' : Function.Surjective pR') :
    Function.Surjective (pushout.map f g f₀ g₀ pS pR' pR hf hg) := by
  let q := pushout.map f g f₀ g₀ pS pR' pR hf hg
  let i : CommRingCat.of q.hom.range ⟶ pushout f₀ g₀ := CommRingCat.ofHom q.hom.range.subtype
  have hl (x : S₀) : pushout.inl f₀ g₀ x ∈ q.hom.range := by
    obtain ⟨y, rfl⟩ := hS x
    exact ⟨pushout.inl f g y, ConcreteCategory.congr_hom (pushout.inl_desc _ _ _) y⟩
  have hr (x : R₀') : pushout.inr f₀ g₀ x ∈ q.hom.range := by
    obtain ⟨y, rfl⟩ := hR' x
    exact ⟨pushout.inr f g y, ConcreteCategory.congr_hom (pushout.inr_desc _ _ _) y⟩
  let s : pushout f₀ g₀ ⟶ CommRingCat.of q.hom.range :=
    pushout.desc (CommRingCat.ofHom ((pushout.inl f₀ g₀).hom.codRestrict _ hl))
      (CommRingCat.ofHom ((pushout.inr f₀ g₀).hom.codRestrict _ hr))
      (CommRingCat.hom_ext (RingHom.ext fun x ↦ Subtype.ext
        (ConcreteCategory.congr_hom (pushout.condition (f := f₀) (g := g₀)) x :)))
  have hs : s ≫ i = 𝟙 _ := by
    refine pushout.hom_ext ?_ ?_ <;> ext x <;> simp [s, i]
  intro x
  obtain ⟨y, hy⟩ := (s x).2
  exact ⟨y, hy.trans (ConcreteCategory.congr_hom hs x)⟩

/-- Let `S'` be a localization of the pushout of `S` and `R'` over `R` at a prime. If `S₀'` is a
local ring and a quotient of `S'` by an ideal generated by elements of the kernel of `R' → R₀'`,
then it is a localization of the pushout of the quotients `S₀` and `R₀'` at a prime. -/
theorem exists_isLocalization_primeCompl_pushout_of_surjective
    {R S R' S' R₀ S₀ R₀' S₀' : CommRingCat.{u}} [IsLocalRing S₀'] {f : R ⟶ S} {g : R ⟶ R'}
    {a : S ⟶ S'} {b : R' ⟶ S'} {f₀ : R₀ ⟶ S₀} {g₀ : R₀ ⟶ R₀'} {a₀ : S₀ ⟶ S₀'} {b₀ : R₀' ⟶ S₀'}
    {pR : R ⟶ R₀} {pS : S ⟶ S₀} {pR' : R' ⟶ R₀'} {pS' : S' ⟶ S₀'}
    (sq : f ≫ a = g ≫ b) (sq₀ : f₀ ≫ a₀ = g₀ ≫ b₀) (hf : f ≫ pS = pR ≫ f₀)
    (hg : g ≫ pR' = pR ≫ g₀) (ha : a ≫ pS' = pS ≫ a₀) (hb : b ≫ pS' = pR' ≫ b₀)
    (hS : Function.Surjective pS) (hR' : Function.Surjective pR') (hS' : Function.Surjective pS')
    (hker : RingHom.ker pS'.hom ≤ (RingHom.ker pR'.hom).map b.hom)
    (H : letI := (pushout.desc a b sq).hom.toAlgebra
      ∃ (q : Ideal ↑(pushout f g)) (_ : q.IsPrime), IsLocalization q.primeCompl S') :
    letI := (pushout.desc a₀ b₀ sq₀).hom.toAlgebra
    ∃ (q : Ideal ↑(pushout f₀ g₀)) (_ : q.IsPrime), IsLocalization q.primeCompl S₀' := by
  let := (pushout.desc a b sq).hom.toAlgebra
  let := (pushout.desc a₀ b₀ sq₀).hom.toAlgebra
  obtain ⟨q, _, _⟩ := H
  let c := pushout.map f g f₀ g₀ pS pR' pR hf hg
  have hc : pushout.desc a b sq ≫ pS' = c ≫ pushout.desc a₀ b₀ sq₀ := by
    refine pushout.hom_ext ?_ ?_ <;> simp [c, ha, hb]
  have := IsLocalization.of_surjective q.primeCompl S' c.hom
    (pushout_map_surjective f g f₀ g₀ pR pS pR' hf hg hS hR') pS'.hom hS'
    (congrArg CommRingCat.Hom.hom hc) <| by
      refine hker.trans (Ideal.map_le_iff_le_comap.2 fun x hx ↦ ?_)
      have hxc : pushout.inr f g x ∈ RingHom.ker c.hom := by
        simp_all [c, RingHom.mem_ker]
      have := Ideal.mem_map_of_mem (algebraMap ↑(pushout f g) S') hxc
      rwa [show algebraMap ↑(pushout f g) S' (pushout.inr f g x) = b x from
        ConcreteCategory.congr_hom (pushout.inr_desc a b sq) x] at this
  exact ⟨_, Ideal.IsPrime.comap _,
    LocalModuleSystem.isLocalization_primeCompl_comap_maximalIdeal (q.primeCompl.map c.hom)⟩

variable {R S M : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module S M]
  {Λ : Type u} [Preorder Λ]
  {A B : Λ ⥤ CommRingCat.{u}} {N : Λ ⥤ AddCommGrpCat.{u}}

section Data

variable (φ : A ⟶ B) (ρ : A ⟶ (Functor.const Λ).obj (CommRingCat.of R))
  (σ : B ⟶ (Functor.const Λ).obj (CommRingCat.of S))
  (ν : N ⟶ (Functor.const Λ).obj (AddCommGrpCat.of M)) (I : Ideal R)

/-! ### The ideals at each stage -/

/-- `I_λ = ρ_λ^{-1}(I)`, the inverse image of `I` at the stage `λ`. -/
def idealA (k : Λ) : Ideal ↑(A.obj k) := I.comap (ρ.app k).hom

/-- The legs `ρ` are compatible with the transition maps of `A`. -/
lemma legA_map {k l : Λ} (h : k ⟶ l) (x : ↑(A.obj k)) :
    ((ρ.app l) ((A.map h) x) : R) = (ρ.app k) x := by simp

/-- The legs `σ` are compatible with the transition maps of `B`. -/
lemma legB_map {k l : Λ} (h : k ⟶ l) (x : ↑(B.obj k)) :
    ((σ.app l) ((B.map h) x) : S) = (σ.app k) x := by simp

/-- Naturality of `φ`, elementwise. -/
lemma phi_map {k l : Λ} (h : k ⟶ l) (x : ↑(A.obj k)) :
    ((φ.app l) ((A.map h) x) : ↑(B.obj l)) = (B.map h) ((φ.app k) x) := by simp

/-- The transition map `A_λ → A_μ` sends `I_λ` into `I_μ`. -/
lemma idealA_le_comap {k l : Λ} (h : k ⟶ l) :
    idealA ρ I k ≤ (idealA ρ I l).comap (A.map h).hom := by
  intro x hx
  rw [Ideal.mem_comap]
  change (ρ.app l) ((A.map h) x) ∈ I
  rw [legA_map ρ h x]
  exact hx

/-- If `I ≠ R` then `I_λ ≠ A_λ`. -/
lemma idealA_ne_top (hI : I ≠ ⊤) (k : Λ) : idealA ρ I k ≠ ⊤ := by
  intro hk
  refine hI (Ideal.eq_top_iff_one I |>.2 ?_)
  have h1 : (1 : ↑(A.obj k)) ∈ idealA ρ I k := by rw [hk]; exact Submodule.mem_top
  have := Ideal.mem_comap.mp h1
  rwa [map_one] at this

/-- `I_λ B_λ`, the ideal of `B_λ` generated by the image of `I_λ`. -/
def idealB (k : Λ) : Ideal ↑(B.obj k) := (idealA ρ I k).map (φ.app k).hom

/-- The image in `B_λ` of an element of `I_λ` lies in `I_λ B_λ`. -/
lemma mem_idealB {k : Λ} {x : ↑(A.obj k)} (hx : x ∈ idealA ρ I k) :
    (φ.app k) x ∈ idealB φ ρ I k :=
  Ideal.mem_map_of_mem _ hx

/-- The map `A_λ → B_λ` sends `I_λ` into `I_λ B_λ`. -/
lemma idealA_le_comap_idealB (k : Λ) :
    idealA ρ I k ≤ (idealB φ ρ I k).comap (φ.app k).hom :=
  fun _ hx ↦ Ideal.mem_comap.2 (mem_idealB φ ρ I hx)

/-- The transition map `B_λ → B_μ` sends `I_λ B_λ` into `I_μ B_μ`. -/
lemma idealB_le_comap {k l : Λ} (h : k ⟶ l) :
    idealB φ ρ I k ≤ (idealB φ ρ I l).comap (B.map h).hom := by
  refine Ideal.map_le_iff_le_comap.2 fun x hx ↦ ?_
  rw [Ideal.mem_comap, Ideal.mem_comap]
  change (B.map h) ((φ.app k) x) ∈ idealB φ ρ I l
  rw [← phi_map φ h x]
  exact mem_idealB φ ρ I (idealA_le_comap ρ I h hx)

/-- The compatibility `hφ` of the legs, elementwise. -/
private theorem sigma_phi_apply
    (hφ : ∀ i, φ.app i ≫ σ.app i = ρ.app i ≫ CommRingCat.ofHom (algebraMap R S))
    (k : Λ) (x : ↑(A.obj k)) :
    ((σ.app k) ((φ.app k) x) : S) = algebraMap R S ((ρ.app k) x) := by
  simpa using ConcreteCategory.congr_hom (hφ k) x

/-- The leg `B_λ → S` sends `I_λ B_λ` into `IS`. -/
lemma idealB_le_comap_legB
    (hφ : ∀ i, φ.app i ≫ σ.app i = ρ.app i ≫ CommRingCat.ofHom (algebraMap R S)) (k : Λ) :
    idealB φ ρ I k ≤ (I.map (algebraMap R S)).comap (σ.app k).hom := by
  refine Ideal.map_le_iff_le_comap.2 fun x hx ↦ ?_
  rw [Ideal.mem_comap, Ideal.mem_comap]
  change (σ.app k) ((φ.app k) x) ∈ I.map (algebraMap R S)
  rw [sigma_phi_apply φ ρ σ hφ k x]
  exact Ideal.mem_map_of_mem _ hx

/-! ### The quotient system on the ring side -/

/-- The functor `λ ↦ A_λ/I_λ`. -/
def funA : Λ ⥤ CommRingCat.{u} where
  obj k := CommRingCat.of (↑(A.obj k) ⧸ idealA ρ I k)
  map h := CommRingCat.ofHom (Ideal.quotientMap _ (A.map h).hom (idealA_le_comap ρ I h))
  map_id k := by
    refine CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ ?_))
    change Ideal.Quotient.mk _ ((A.map (𝟙 k)).hom x) = Ideal.Quotient.mk _ x
    simp [A.map_id]
  map_comp {k l m} f g := by
    refine CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ ?_))
    change Ideal.Quotient.mk _ ((A.map (f ≫ g)).hom x)
      = Ideal.Quotient.mk _ ((A.map g).hom ((A.map f).hom x))
    simp [A.map_comp]

/-- The functor `λ ↦ B_λ/I_λ B_λ`. -/
def funB : Λ ⥤ CommRingCat.{u} where
  obj k := CommRingCat.of (↑(B.obj k) ⧸ idealB φ ρ I k)
  map h := CommRingCat.ofHom (Ideal.quotientMap _ (B.map h).hom (idealB_le_comap φ ρ I h))
  map_id k := by
    refine CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ ?_))
    change Ideal.Quotient.mk _ ((B.map (𝟙 k)).hom x) = Ideal.Quotient.mk _ x
    simp [B.map_id]
  map_comp {k l m} f g := by
    refine CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ ?_))
    change Ideal.Quotient.mk _ ((B.map (f ≫ g)).hom x)
      = Ideal.Quotient.mk _ ((B.map g).hom ((B.map f).hom x))
    simp [B.map_comp]

/-- The transition maps of `funB` on representatives. -/
lemma funB_map_mk {k l : Λ} (h : k ⟶ l) (x : ↑(B.obj k)) :
    ((funB φ ρ I).map h) (Ideal.Quotient.mk (idealB φ ρ I k) x)
      = Ideal.Quotient.mk (idealB φ ρ I l) ((B.map h) x) :=
  rfl

/-- The transition map `B_λ/I_λ B_λ → B_μ/I_μ B_μ`, as a ring homomorphism. -/
def qmapB {k l : Λ} (h : k ⟶ l) :
    (↑(B.obj k) ⧸ idealB φ ρ I k) →+* (↑(B.obj l) ⧸ idealB φ ρ I l) :=
  Ideal.quotientMap (idealB φ ρ I l) (B.map h).hom (idealB_le_comap φ ρ I h)

/-- The system of quotient maps `A_λ/I_λ → B_λ/I_λ B_λ`. -/
def funPhi : funA ρ I ⟶ funB φ ρ I where
  app k := CommRingCat.ofHom
    (Ideal.quotientMap (idealB φ ρ I k) (φ.app k).hom (idealA_le_comap_idealB φ ρ I k))
  naturality {k l} h := by
    refine CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ ?_))
    change Ideal.Quotient.mk (idealB φ ρ I l) ((φ.app l) ((A.map h) x))
      = Ideal.Quotient.mk (idealB φ ρ I l) ((B.map h) ((φ.app k) x))
    rw [phi_map φ h x]

/-- The cocone leg `A_λ/I_λ → R/I`. -/
def legA : funA ρ I ⟶ (Functor.const Λ).obj (CommRingCat.of (R ⧸ I)) where
  app k := CommRingCat.ofHom (Ideal.quotientMap I (ρ.app k).hom le_rfl)
  naturality {k l} h := by
    refine CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ ?_))
    change Ideal.Quotient.mk _ ((ρ.app l).hom ((A.map h).hom x))
      = ((Functor.const Λ).obj (CommRingCat.of (R ⧸ I))).map h
          (Ideal.Quotient.mk _ ((ρ.app k).hom x))
    rw [show ((ρ.app l).hom ((A.map h).hom x) : R) = (ρ.app l) ((A.map h) x) from rfl,
      legA_map ρ h x]
    rfl

/-- The cocone leg `B_λ/I_λ B_λ → S/IS`. -/
def legB (hφ : ∀ i, φ.app i ≫ σ.app i = ρ.app i ≫ CommRingCat.ofHom (algebraMap R S)) :
    funB φ ρ I ⟶ (Functor.const Λ).obj (CommRingCat.of (S ⧸ I.map (algebraMap R S))) where
  app k := CommRingCat.ofHom
    (Ideal.quotientMap _ (σ.app k).hom (idealB_le_comap_legB φ ρ σ I hφ k))
  naturality {k l} h := by
    refine CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ ?_))
    change Ideal.Quotient.mk _ ((σ.app l).hom ((B.map h).hom x))
      = ((Functor.const Λ).obj (CommRingCat.of (S ⧸ I.map (algebraMap R S)))).map h
          (Ideal.Quotient.mk _ ((σ.app k).hom x))
    rw [show ((σ.app l).hom ((B.map h).hom x) : S) = (σ.app l) ((B.map h) x) from rfl,
      legB_map σ h x]
    rfl

/-! ### The quotient system on the module side -/

variable (mod : ∀ i, Module ↑(B.obj i) ↑(N.obj i))
  (hsmul : ∀ ⦃i j : Λ⦄ (h : i ⟶ j) (b : ↑(B.obj i)) (m : ↑(N.obj i)),
    N.map h (b • m) = B.map h b • N.map h m)

/-- The transition map `N_λ → N_μ`, as a map semilinear over `B_λ → B_μ`. -/
def modMap {k l : Λ} (h : k ⟶ l) : ↑(N.obj k) →ₛₗ[(B.map h).hom] ↑(N.obj l) :=
  ⟨(N.map h).hom.toAddHom, hsmul h⟩

/-- The submodule `I_λ N_λ`. -/
def subN (k : Λ) : Submodule ↑(B.obj k) ↑(N.obj k) :=
  (idealB φ ρ I k) • (⊤ : Submodule ↑(B.obj k) ↑(N.obj k))

/-- The transition map `N_λ → N_μ` sends `I_λ N_λ` into `I_μ N_μ`. -/
lemma subN_le_comap {k l : Λ} (h : k ⟶ l) :
    subN φ ρ I mod k ≤ Submodule.comap (modMap mod hsmul h) (subN φ ρ I mod l) := by
  refine Submodule.smul_le.2 fun b hb n _ ↦ ?_
  rw [Submodule.mem_comap]
  change (N.map h) (b • n) ∈ subN φ ρ I mod l
  rw [hsmul h b n]
  exact Submodule.smul_mem_smul (idealB_le_comap φ ρ I h hb) Submodule.mem_top

/-- The functor `λ ↦ N_λ/I_λ N_λ`. -/
def funN : Λ ⥤ AddCommGrpCat.{u} where
  obj k := AddCommGrpCat.of (↑(N.obj k) ⧸ subN φ ρ I mod k)
  map h := AddCommGrpCat.ofHom
    (Submodule.mapQ _ _ (modMap mod hsmul h) (subN_le_comap φ ρ I mod hsmul h)).toAddMonoidHom
  map_id k := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ ?_)
    induction x using Submodule.Quotient.induction_on with
    | _ z =>
      change Submodule.Quotient.mk ((N.map (𝟙 k)) z)
        = (Submodule.Quotient.mk z : ↑(N.obj k) ⧸ subN φ ρ I mod k)
      simp [N.map_id]
  map_comp {k l m} f g := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ ?_)
    induction x using Submodule.Quotient.induction_on with
    | _ z =>
      change Submodule.Quotient.mk ((N.map (f ≫ g)) z)
        = (Submodule.Quotient.mk ((N.map g) ((N.map f) z)) : ↑(N.obj m) ⧸ subN φ ρ I mod m)
      simp [N.map_comp]

/-- The transition maps of `funN` on representatives. -/
lemma funN_map_mk {k l : Λ} (h : k ⟶ l) (x : ↑(N.obj k)) :
    ((funN φ ρ I mod hsmul).map h) (Submodule.Quotient.mk x)
      = (Submodule.Quotient.mk ((N.map h) x) : ↑(N.obj l) ⧸ subN φ ρ I mod l) :=
  rfl

/-- The leg `N_λ → M` of the module cocone, as an additive map. -/
def modLegHom (k : Λ) : ↑(N.obj k) →+ M := (ν.app k).hom

/-- The leg `N_λ → M`, as a map semilinear over `B_λ → S`. -/
def modLegMap
    (hν : ∀ (i : Λ) (b : ↑(B.obj i)) (m : ↑(N.obj i)),
      (ν.app i (b • m) : M) = HSMul.hSMul (α := S) (β := M) (σ.app i b) (ν.app i m))
    (k : Λ) : ↑(N.obj k) →ₛₗ[DCAG.SpreadingOut.LocalModuleSystem.legHom σ k] M :=
  ⟨(modLegHom ν k).toAddHom, hν k⟩

/-- The leg `N_λ → M` is semilinear over `σ_λ : B_λ → S`. -/
lemma modLegHom_smul
    (hν : ∀ (i : Λ) (b : ↑(B.obj i)) (m : ↑(N.obj i)),
      (ν.app i (b • m) : M) = HSMul.hSMul (α := S) (β := M) (σ.app i b) (ν.app i m))
    (k : Λ) (b : ↑(B.obj k)) (m : ↑(N.obj k)) :
    (modLegHom ν k) (b • m)
      = HSMul.hSMul (α := S) (β := M) ((σ.app k) b) (modLegHom ν k m) :=
  hν k b m

/-- The leg `N_λ → M` sends `I_λ N_λ` into `IM`. -/
lemma subN_le_comap_leg
    (hφ : ∀ i, φ.app i ≫ σ.app i = ρ.app i ≫ CommRingCat.ofHom (algebraMap R S))
    (hν : ∀ (i : Λ) (b : ↑(B.obj i)) (m : ↑(N.obj i)),
      (ν.app i (b • m) : M) = HSMul.hSMul (α := S) (β := M) (σ.app i b) (ν.app i m))
    (k : Λ) :
    subN φ ρ I mod k ≤ Submodule.comap (modLegMap σ ν mod hν k)
      ((I.map (algebraMap R S)) • (⊤ : Submodule S M)) := by
  refine Submodule.smul_le.2 fun b hb n _ ↦ ?_
  have key : (modLegHom ν k) (b • n)
      = HSMul.hSMul (α := S) (β := M) (DCAG.SpreadingOut.LocalModuleSystem.legHom σ k b)
          (modLegHom ν k n) := hν k b n
  rw [Submodule.mem_comap]
  change (modLegHom ν k) (b • n) ∈ (I.map (algebraMap R S)) • (⊤ : Submodule S M)
  rw [key]
  exact Submodule.smul_mem_smul (idealB_le_comap_legB φ ρ σ I hφ k hb) Submodule.mem_top

/-- The legs `N_λ → M` are compatible with the transition maps of `N`. -/
lemma legN_map {k l : Λ} (h : k ⟶ l) (x : ↑(N.obj k)) :
    (modLegHom ν l) ((N.map h) x) = (modLegHom ν k) x := by simp [modLegHom]

/-- The cocone leg `N_λ/I_λ N_λ → M/IM`. -/
def legN
    (hφ : ∀ i, φ.app i ≫ σ.app i = ρ.app i ≫ CommRingCat.ofHom (algebraMap R S))
    (hν : ∀ (i : Λ) (b : ↑(B.obj i)) (m : ↑(N.obj i)),
      (ν.app i (b • m) : M) = HSMul.hSMul (α := S) (β := M) (σ.app i b) (ν.app i m)) :
    funN φ ρ I mod hsmul ⟶ (Functor.const Λ).obj
      (AddCommGrpCat.of (M ⧸ (I.map (algebraMap R S)) • (⊤ : Submodule S M))) where
  app k := AddCommGrpCat.ofHom (Submodule.mapQ _ _ (modLegMap σ ν mod hν k)
    (subN_le_comap_leg φ ρ σ ν I mod hφ hν k)).toAddMonoidHom
  naturality {k l} h := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ ?_)
    induction x using Submodule.Quotient.induction_on with
    | _ z =>
      change (Submodule.Quotient.mk ((modLegHom ν l) ((N.map h) z)) :
          M ⧸ (I.map (algebraMap R S)) • (⊤ : Submodule S M))
        = Submodule.Quotient.mk ((modLegHom ν k) z)
      rw [legN_map ν h z]

/-- The legs `legN` on representatives. -/
lemma legN_app_mk
    (hφ : ∀ i, φ.app i ≫ σ.app i = ρ.app i ≫ CommRingCat.ofHom (algebraMap R S))
    (hν : ∀ (i : Λ) (b : ↑(B.obj i)) (m : ↑(N.obj i)),
      (ν.app i (b • m) : M) = HSMul.hSMul (α := S) (β := M) (σ.app i b) (ν.app i m))
    (k : Λ) (x : ↑(N.obj k)) :
    ((legN φ ρ σ ν I mod hsmul hφ hν).app k) (Submodule.Quotient.mk x)
      = (Submodule.Quotient.mk ((modLegHom ν k) x) :
          M ⧸ (I.map (algebraMap R S)) • (⊤ : Submodule S M)) :=
  rfl

/-! ### The three colimits -/

/-- Composites of transition maps of `B` along a preorder depend only on the endpoints. -/
lemma map_map_B {k l m : Λ} (f : k ⟶ l) (g : l ⟶ m) (f' : k ⟶ m) (x : ↑(B.obj k)) :
    (B.map g) ((B.map f) x) = (B.map f') x := by
  rw [← CategoryTheory.comp_apply, ← B.map_comp, Subsingleton.elim (f ≫ g) f']

/-- Composites of transition maps of `N` along a preorder depend only on the endpoints. -/
lemma map_map_N {k l m : Λ} (f : k ⟶ l) (g : l ⟶ m) (f' : k ⟶ m) (x : ↑(N.obj k)) :
    (N.map g) ((N.map f) x) = (N.map f') x := by
  rw [← CategoryTheory.comp_apply, ← N.map_comp, Subsingleton.elim (f ≫ g) f']

section Colimits

variable [Nonempty Λ] [IsDirected Λ (· ≤ ·)]

/-- The colimit of the `A_λ/I_λ` is `R/I`: the legs are injective and jointly surjective. -/
noncomputable def legAIsColimit (hR : IsColimit (Cocone.mk (CommRingCat.of R) ρ)) :
    IsColimit (Cocone.mk (CommRingCat.of (R ⧸ I)) (legA ρ I)) := by
  refine DCAG.SpreadingOut.LocalModuleSystem.isColimitCommRingCatOf _ _ ?_ ?_
  · intro x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨k, a, ha⟩ := Concrete.isColimit_exists_rep A hR r
    exact ⟨k, Ideal.Quotient.mk (idealA ρ I k) a, congrArg (Ideal.Quotient.mk I) ha⟩
  · intro k y hy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨k, 𝟙 k, ?_⟩
    have hmem : ((ρ.app k) a : R) ∈ I := Ideal.Quotient.eq_zero_iff_mem.1 hy
    have h0 : Ideal.Quotient.mk (idealA ρ I k) a = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hmem
    rw [(funA ρ I).map_id]
    exact h0

/-- An element of `IS` comes from `I_λ B_λ` at a finite stage. -/
lemma exists_stage_mem_idealB
    (hφ : ∀ i, φ.app i ≫ σ.app i = ρ.app i ≫ CommRingCat.ofHom (algebraMap R S))
    (hR : IsColimit (Cocone.mk (CommRingCat.of R) ρ))
    (hσ : IsColimit (Cocone.mk (CommRingCat.of S) σ))
    (x : S) (hx : x ∈ I.map (algebraMap R S)) :
    ∃ (m : Λ) (c : ↑(B.obj m)), ((σ.app m) c : S) = x ∧ c ∈ idealB φ ρ I m := by
  have hx' : x ∈ I • (⊤ : Submodule R S) := by rw [Ideal.smul_top_eq_map]; exact hx
  refine Submodule.smul_induction_on hx' ?_ ?_
  · intro r hr s _
    obtain ⟨k₁, a, ha⟩ := Concrete.isColimit_exists_rep A hR r
    obtain ⟨k₂, b, hb⟩ := Concrete.isColimit_exists_rep B hσ s
    obtain ⟨m, h₁, h₂⟩ := directed_of (· ≤ ·) k₁ k₂
    refine ⟨m, (φ.app m) ((A.map (homOfLE h₁)) a) * (B.map (homOfLE h₂)) b, ?_, ?_⟩
    · rw [map_mul, sigma_phi_apply φ ρ σ hφ m, legA_map ρ (homOfLE h₁) a, ha,
        legB_map σ (homOfLE h₂) b, hb, Algebra.smul_def]
    · refine Ideal.mul_mem_right _ _ (mem_idealB φ ρ I ?_)
      refine idealA_le_comap ρ I (homOfLE h₁) ?_
      change ((ρ.app k₁) a : R) ∈ I
      rw [ha]; exact hr
  · rintro x y ⟨m₁, c₁, hc₁, hm₁⟩ ⟨m₂, c₂, hc₂, hm₂⟩
    obtain ⟨m, h₁, h₂⟩ := directed_of (· ≤ ·) m₁ m₂
    refine ⟨m, (B.map (homOfLE h₁)) c₁ + (B.map (homOfLE h₂)) c₂, ?_, ?_⟩
    · rw [map_add, legB_map σ (homOfLE h₁) c₁, legB_map σ (homOfLE h₂) c₂, hc₁, hc₂]
    · exact Ideal.add_mem _ (idealB_le_comap φ ρ I (homOfLE h₁) hm₁)
        (idealB_le_comap φ ρ I (homOfLE h₂) hm₂)

/-- The colimit of the `B_λ/I_λ B_λ` is `S/IS`. -/
noncomputable def legBIsColimit
    (hφ : ∀ i, φ.app i ≫ σ.app i = ρ.app i ≫ CommRingCat.ofHom (algebraMap R S))
    (hR : IsColimit (Cocone.mk (CommRingCat.of R) ρ))
    (hσ : IsColimit (Cocone.mk (CommRingCat.of S) σ)) :
    IsColimit (Cocone.mk (CommRingCat.of (S ⧸ I.map (algebraMap R S))) (legB φ ρ σ I hφ)) := by
  refine DCAG.SpreadingOut.LocalModuleSystem.isColimitCommRingCatOf _ _ ?_ ?_
  · intro x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨k, b, hb⟩ := Concrete.isColimit_exists_rep B hσ s
    exact ⟨k, Ideal.Quotient.mk (idealB φ ρ I k) b,
      congrArg (Ideal.Quotient.mk (I.map (algebraMap R S))) hb⟩
  · intro k y hy
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hmem : ((σ.app k) b : S) ∈ I.map (algebraMap R S) := Ideal.Quotient.eq_zero_iff_mem.1 hy
    obtain ⟨m, c, hc, hcmem⟩ := exists_stage_mem_idealB φ ρ σ I hφ hR hσ _ hmem
    obtain ⟨p, hkp, hmp⟩ := directed_of (· ≤ ·) k m
    obtain ⟨q, f, g, h⟩ := (IsColimit.eq_iff B hσ (xi := (B.map (homOfLE hkp)) b)
      (xj := (B.map (homOfLE hmp)) c)).1
      ((legB_map σ (homOfLE hkp) b).trans (hc.symm.trans (legB_map σ (homOfLE hmp) c).symm))
    refine ⟨q, homOfLE hkp ≫ f, ?_⟩
    have h1 : (B.map (homOfLE hkp ≫ f)) b = (B.map (homOfLE hmp ≫ g)) c := by
      rw [← map_map_B _ f _ b, ← map_map_B _ g _ c]
      exact h
    rw [funB_map_mk, h1]
    exact Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.mem_comap.1 (idealB_le_comap φ ρ I (homOfLE hmp ≫ g) hcmem))

include hsmul in
/-- An element of `IM` comes from `I_λ N_λ` at a finite stage. -/
lemma exists_stage_mem_subN
    (hφ : ∀ i, φ.app i ≫ σ.app i = ρ.app i ≫ CommRingCat.ofHom (algebraMap R S))
    (hν : ∀ (i : Λ) (b : ↑(B.obj i)) (m : ↑(N.obj i)),
      (ν.app i (b • m) : M) = HSMul.hSMul (α := S) (β := M) (σ.app i b) (ν.app i m))
    (hR : IsColimit (Cocone.mk (CommRingCat.of R) ρ))
    (hσ : IsColimit (Cocone.mk (CommRingCat.of S) σ))
    (hM : IsColimit (Cocone.mk (AddCommGrpCat.of M) ν))
    (x : M) (hx : x ∈ (I.map (algebraMap R S)) • (⊤ : Submodule S M)) :
    ∃ (m : Λ) (w : ↑(N.obj m)), (modLegHom ν m) w = x ∧ w ∈ subN φ ρ I mod m := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr n _
    obtain ⟨k₁, c, hc, hcmem⟩ := exists_stage_mem_idealB φ ρ σ I hφ hR hσ r hr
    obtain ⟨k₂, w, hw⟩ := Concrete.isColimit_exists_rep N hM n
    obtain ⟨m, h₁, h₂⟩ := directed_of (· ≤ ·) k₁ k₂
    refine ⟨m, (B.map (homOfLE h₁)) c • (N.map (homOfLE h₂)) w, ?_, ?_⟩
    · rw [modLegHom_smul σ ν mod hν m ((B.map (homOfLE h₁)) c) ((N.map (homOfLE h₂)) w),
        legB_map σ (homOfLE h₁) c, hc, legN_map ν (homOfLE h₂) w,
        show (modLegHom ν k₂) w = n from hw]
    · exact Submodule.smul_mem_smul
        (Ideal.mem_comap.1 (idealB_le_comap φ ρ I (homOfLE h₁) hcmem)) Submodule.mem_top
  · rintro x y ⟨m₁, w₁, hw₁, hs₁⟩ ⟨m₂, w₂, hw₂, hs₂⟩
    obtain ⟨m, h₁, h₂⟩ := directed_of (· ≤ ·) m₁ m₂
    refine ⟨m, (N.map (homOfLE h₁)) w₁ + (N.map (homOfLE h₂)) w₂, ?_, ?_⟩
    · rw [map_add, legN_map ν (homOfLE h₁) w₁, legN_map ν (homOfLE h₂) w₂, hw₁, hw₂]
    · exact Submodule.add_mem _ (subN_le_comap φ ρ I mod hsmul (homOfLE h₁) hs₁)
        (subN_le_comap φ ρ I mod hsmul (homOfLE h₂) hs₂)

/-- The colimit of the `N_λ/I_λ N_λ` is `M/IM`. -/
noncomputable def legNIsColimit
    (hφ : ∀ i, φ.app i ≫ σ.app i = ρ.app i ≫ CommRingCat.ofHom (algebraMap R S))
    (hν : ∀ (i : Λ) (b : ↑(B.obj i)) (m : ↑(N.obj i)),
      (ν.app i (b • m) : M) = HSMul.hSMul (α := S) (β := M) (σ.app i b) (ν.app i m))
    (hR : IsColimit (Cocone.mk (CommRingCat.of R) ρ))
    (hσ : IsColimit (Cocone.mk (CommRingCat.of S) σ))
    (hM : IsColimit (Cocone.mk (AddCommGrpCat.of M) ν)) :
    IsColimit (Cocone.mk (AddCommGrpCat.of (M ⧸ (I.map (algebraMap R S)) • (⊤ : Submodule S M)))
      (legN φ ρ σ ν I mod hsmul hφ hν)) := by
  refine DCAG.SpreadingOut.LocalModuleSystem.isColimitAddCommGrpCatOf _ _ ?_ ?_
  · intro x
    obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨k, w, hw⟩ := Concrete.isColimit_exists_rep N hM n
    exact ⟨k, Submodule.Quotient.mk w, congrArg Submodule.Quotient.mk hw⟩
  · intro k y hy
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hmem : (modLegHom ν k) w ∈ (I.map (algebraMap R S)) • (⊤ : Submodule S M) :=
      (Submodule.Quotient.mk_eq_zero _).1 hy
    obtain ⟨m, v, hv, hvmem⟩ := exists_stage_mem_subN φ ρ σ ν I mod hsmul hφ hν hR hσ hM _ hmem
    obtain ⟨p, hkp, hmp⟩ := directed_of (· ≤ ·) k m
    obtain ⟨q, f, g, h⟩ := (IsColimit.eq_iff N hM (xi := (N.map (homOfLE hkp)) w)
      (xj := (N.map (homOfLE hmp)) v)).1
      ((legN_map ν (homOfLE hkp) w).trans (hv.symm.trans (legN_map ν (homOfLE hmp) v).symm))
    refine ⟨q, homOfLE hkp ≫ f, ?_⟩
    have h1 : (N.map (homOfLE hkp ≫ f)) w = (N.map (homOfLE hmp ≫ g)) v := by
      rw [← map_map_N _ f _ w, ← map_map_N _ g _ v]
      exact h
    rw [funN_map_mk, h1]
    exact (Submodule.Quotient.mk_eq_zero _).2
      (subN_le_comap φ ρ I mod hsmul (homOfLE hmp ≫ g) hvmem)

end Colimits

/-! ### The remaining conditions of 00QX for the quotient system -/

/-- Each `N_λ/I_λ N_λ` is a module over `B_λ/I_λ B_λ`. -/
@[instance_reducible]
def modQ (k : Λ) : Module ↑((funB φ ρ I).obj k) ↑((funN φ ρ I mod hsmul).obj k) :=
  inferInstanceAs (Module (↑(B.obj k) ⧸ idealB φ ρ I k)
    (↑(N.obj k) ⧸ (idealB φ ρ I k) • (⊤ : Submodule ↑(B.obj k) ↑(N.obj k))))

/-- The transition maps of `funN` are semilinear over those of `funB`. -/
lemma hsmulQ ⦃i j : Λ⦄ (h : i ⟶ j) (b : ↑((funB φ ρ I).obj i))
    (m : ↑((funN φ ρ I mod hsmul).obj i)) :
    let _ := modQ φ ρ I mod hsmul
    (funN φ ρ I mod hsmul).map h (b • m)
      = (funB φ ρ I).map h b • (funN φ ρ I mod hsmul).map h m := by
  let _ := modQ φ ρ I mod hsmul
  obtain ⟨β, rfl⟩ := Ideal.Quotient.mk_surjective (I := idealB φ ρ I i) b
  obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective (subN φ ρ I mod i) m
  exact congrArg Submodule.Quotient.mk (hsmul h β n)

/-- The quotient system satisfies the compatibility `hφ` of the original one, with the
legs `legA`, `legB` and the map `R/I → S/IS`. -/
lemma hphiQ
    (hφ : ∀ i, φ.app i ≫ σ.app i = ρ.app i ≫ CommRingCat.ofHom (algebraMap R S)) (i : Λ) :
    (funPhi φ ρ I).app i ≫ (legB φ ρ σ I hφ).app i
      = (legA ρ I).app i ≫ CommRingCat.ofHom
          (algebraMap (R ⧸ I) (S ⧸ I.map (algebraMap R S))) := by
  refine CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun a ↦ ?_))
  change Ideal.Quotient.mk (I.map (algebraMap R S)) ((σ.app i) ((φ.app i) a))
    = Ideal.Quotient.mk (I.map (algebraMap R S)) (algebraMap R S ((ρ.app i) a))
  rw [sigma_phi_apply φ ρ σ hφ i a]

/-- The legs `legN` are semilinear over the legs `legB`. -/
lemma hnuQ
    (hφ : ∀ i, φ.app i ≫ σ.app i = ρ.app i ≫ CommRingCat.ofHom (algebraMap R S))
    (hν : ∀ (i : Λ) (b : ↑(B.obj i)) (m : ↑(N.obj i)),
      (ν.app i (b • m) : M) = HSMul.hSMul (α := S) (β := M) (σ.app i b) (ν.app i m))
    (i : Λ) (b : ↑((funB φ ρ I).obj i)) (m : ↑((funN φ ρ I mod hsmul).obj i)) :
    let _ := modQ φ ρ I mod hsmul
    ((legN φ ρ σ ν I mod hsmul hφ hν).app i (b • m) :
        M ⧸ (I.map (algebraMap R S)) • (⊤ : Submodule S M))
      = HSMul.hSMul (α := S ⧸ I.map (algebraMap R S))
          (β := M ⧸ (I.map (algebraMap R S)) • (⊤ : Submodule S M))
          ((legB φ ρ σ I hφ).app i b) ((legN φ ρ σ ν I mod hsmul hφ hν).app i m) := by
  let _ := modQ φ ρ I mod hsmul
  obtain ⟨β, rfl⟩ := Ideal.Quotient.mk_surjective (I := idealB φ ρ I i) b
  obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective (subN φ ρ I mod i) m
  exact congrArg Submodule.Quotient.mk (hν i β n)

/-- The map induced on quotients by a local homomorphism of local rings is local. -/
lemma isLocalHom_quotientMap {A₀ B₀ : Type*} [CommRing A₀] [CommRing B₀] [IsLocalRing A₀]
    [IsLocalRing B₀] (f : A₀ →+* B₀) [IsLocalHom f] {JA : Ideal A₀} (JB : Ideal B₀)
    (hJA : JA ≠ ⊤) (hJB : JB ≠ ⊤) (h : JA ≤ JB.comap f) :
    IsLocalHom (Ideal.quotientMap JB f h) := by
  have : Nontrivial (A₀ ⧸ JA) := Ideal.Quotient.nontrivial_iff.mpr hJA
  have : Nontrivial (B₀ ⧸ JB) := Ideal.Quotient.nontrivial_iff.mpr hJB
  have hA : IsLocalHom (Ideal.Quotient.mk JA) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have hB : IsLocalHom (Ideal.Quotient.mk JB) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  refine ⟨fun a ha ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  have h1 : IsUnit ((Ideal.Quotient.mk JB) (f x)) := ha
  exact IsUnit.map (Ideal.Quotient.mk JA) (IsLocalHom.map_nonunit (f := f) x
    (IsLocalHom.map_nonunit (f := Ideal.Quotient.mk JB) (f x) h1))

/-- The image of `I_λ` in `B_λ` is a proper ideal. -/
lemma idealB_ne_top (hI : I ≠ ⊤) (hAlocal : ∀ i, IsLocalRing ↑(A.obj i))
    (hBlocal : ∀ i, IsLocalRing ↑(B.obj i)) (hφlocal : ∀ i, IsLocalHom (φ.app i).hom) (k : Λ) :
    idealB φ ρ I k ≠ ⊤ := by
  have := hAlocal k
  have := hBlocal k
  have := hφlocal k
  intro hk
  have h1 : (1 : ↑(B.obj k)) ∈ idealB φ ρ I k := by rw [hk]; exact Submodule.mem_top
  refine (IsLocalRing.maximalIdeal.isMaximal ↑(B.obj k)).ne_top (Ideal.eq_top_iff_one _ |>.2 ?_)
  refine (Ideal.map_le_iff_le_comap.2 fun x hx ↦ ?_ : idealB φ ρ I k
    ≤ IsLocalRing.maximalIdeal ↑(B.obj k)) h1
  rw [Ideal.mem_comap]
  by_contra hmem
  have hu : IsUnit ((φ.app k).hom x) := IsLocalRing.notMem_maximalIdeal.1 hmem
  have hxu : IsUnit x := IsLocalHom.map_nonunit (f := (φ.app k).hom) x hu
  exact (IsLocalRing.notMem_maximalIdeal.2 hxu)
    (IsLocalRing.le_maximalIdeal (idealA_ne_top ρ I hI k) hx)

/-- Each `A_λ/I_λ` is a local ring. -/
lemma hAlocalQ (hI : I ≠ ⊤) (hAlocal : ∀ i, IsLocalRing ↑(A.obj i)) (k : Λ) :
    IsLocalRing ↑((funA ρ I).obj k) := by
  have := hAlocal k
  have : Nontrivial ↑((funA ρ I).obj k) :=
    Ideal.Quotient.nontrivial_iff.mpr (idealA_ne_top ρ I hI k)
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk (idealA ρ I k))
    Ideal.Quotient.mk_surjective

/-- Each `B_λ/I_λ B_λ` is a local ring. -/
lemma hBlocalQ (hI : I ≠ ⊤) (hAlocal : ∀ i, IsLocalRing ↑(A.obj i))
    (hBlocal : ∀ i, IsLocalRing ↑(B.obj i)) (hφlocal : ∀ i, IsLocalHom (φ.app i).hom) (k : Λ) :
    IsLocalRing ↑((funB φ ρ I).obj k) := by
  have := hBlocal k
  have : Nontrivial ↑((funB φ ρ I).obj k) :=
    Ideal.Quotient.nontrivial_iff.mpr (idealB_ne_top φ ρ I hI hAlocal hBlocal hφlocal k)
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk (idealB φ ρ I k))
    Ideal.Quotient.mk_surjective

/-- Each `A_λ/I_λ → B_λ/I_λ B_λ` is a local homomorphism. -/
lemma hphilocalQ (hI : I ≠ ⊤) (hAlocal : ∀ i, IsLocalRing ↑(A.obj i))
    (hBlocal : ∀ i, IsLocalRing ↑(B.obj i)) (hφlocal : ∀ i, IsLocalHom (φ.app i).hom) (k : Λ) :
    IsLocalHom ((funPhi φ ρ I).app k).hom := by
  have := hAlocal k
  have := hBlocal k
  have := hφlocal k
  exact isLocalHom_quotientMap (φ.app k).hom (idealB φ ρ I k) (idealA_ne_top ρ I hI k)
    (idealB_ne_top φ ρ I hI hAlocal hBlocal hφlocal k) (idealA_le_comap_idealB φ ρ I k)

/-- Each transition map `A_λ/I_λ → A_μ/I_μ` is a local homomorphism. -/
lemma hAmaplocalQ (hI : I ≠ ⊤) (hAlocal : ∀ i, IsLocalRing ↑(A.obj i))
    (hAmaplocal : ∀ ⦃i j : Λ⦄ (h : i ⟶ j), IsLocalHom (A.map h).hom)
    ⦃k l : Λ⦄ (h : k ⟶ l) : IsLocalHom ((funA ρ I).map h).hom := by
  have := hAlocal k
  have := hAlocal l
  have := hAmaplocal h
  exact isLocalHom_quotientMap (A.map h).hom (idealA ρ I l) (idealA_ne_top ρ I hI k)
    (idealA_ne_top ρ I hI l) (idealA_le_comap ρ I h)

/-- Each `A_λ/I_λ` is essentially of finite type over `ℤ`. -/
lemma hAftQ (hAft : ∀ i, Algebra.EssFiniteType ℤ ↑(A.obj i)) (k : Λ) :
    Algebra.EssFiniteType ℤ ↑((funA ρ I).obj k) := by
  have := hAft k
  exact inferInstanceAs (Algebra.EssFiniteType ℤ (↑(A.obj k) ⧸ idealA ρ I k))

/-- Each `A_λ/I_λ → B_λ/I_λ B_λ` is essentially of finite type. -/
lemma hphiftQ (hφft : ∀ i, (φ.app i).hom.EssFiniteType) (k : Λ) :
    ((funPhi φ ρ I).app k).hom.EssFiniteType := by
  let algAB : Algebra ↑(A.obj k) ↑(B.obj k) := (φ.app k).hom.toAlgebra
  have hft : Algebra.EssFiniteType ↑(A.obj k) ↑(B.obj k) := hφft k
  let algQQ : Algebra (↑(A.obj k) ⧸ idealA ρ I k) (↑(B.obj k) ⧸ idealB φ ρ I k) :=
    Ideal.Quotient.algebraQuotientMapQuotient
  have h1 : Algebra.EssFiniteType (↑(A.obj k) ⧸ idealA ρ I k) (↑(B.obj k) ⧸ idealB φ ρ I k) :=
    Algebra.EssFiniteType.quotient_map ↑(A.obj k) ↑(B.obj k) (idealA ρ I k)
  change RingHom.EssFiniteType
    (algebraMap (↑(A.obj k) ⧸ idealA ρ I k) (↑(B.obj k) ⧸ idealB φ ρ I k))
  exact (RingHom.essFiniteType_algebraMap
    (R := ↑(A.obj k) ⧸ idealA ρ I k) (S := ↑(B.obj k) ⧸ idealB φ ρ I k)).mpr h1

/-- Each `N_λ/I_λ N_λ` is a finite `B_λ/I_λ B_λ`-module. -/
lemma hNfinQ (hNfin : ∀ i, Module.Finite ↑(B.obj i) ↑(N.obj i)) (k : Λ) :
    letI := modQ φ ρ I mod hsmul
    Module.Finite ↑((funB φ ρ I).obj k) ↑((funN φ ρ I mod hsmul).obj k) := by
  change Module.Finite (↑(B.obj k) ⧸ idealB φ ρ I k)
    (↑(N.obj k) ⧸ (idealB φ ρ I k) • (⊤ : Submodule ↑(B.obj k) ↑(N.obj k)))
  have := hNfin k
  have : Module.Finite ↑(B.obj k)
      (↑(N.obj k) ⧸ (idealB φ ρ I k) • (⊤ : Submodule ↑(B.obj k) ↑(N.obj k))) :=
    Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  exact Module.Finite.of_restrictScalars_finite ↑(B.obj k) (↑(B.obj k) ⧸ idealB φ ρ I k) _

/-- If `B_μ` is a localization of `B_λ ⊗_{A_λ} A_μ` at a prime, then `B_μ/I_μ B_μ` is a
localization of `(B_λ/I_λ B_λ) ⊗_{A_λ/I_λ} (A_μ/I_μ)` at a prime. -/
lemma isLocalization_funB_map (hI : I ≠ ⊤) (hAlocal : ∀ i, IsLocalRing ↑(A.obj i))
    (hBlocal : ∀ i, IsLocalRing ↑(B.obj i)) (hφlocal : ∀ i, IsLocalHom (φ.app i).hom)
    (hBloc : ∀ ⦃i j : Λ⦄ (h : i ⟶ j),
      letI := (pushout.desc (B.map h) (φ.app j) (φ.naturality h).symm).hom.toAlgebra
      ∃ (q : Ideal ↑(pushout (φ.app i) (A.map h))) (_ : q.IsPrime),
        IsLocalization q.primeCompl ↑(B.obj j))
    ⦃k l : Λ⦄ (h : k ⟶ l) :
    letI := (pushout.desc ((funB φ ρ I).map h) ((funPhi φ ρ I).app l)
      ((funPhi φ ρ I).naturality h).symm).hom.toAlgebra
    ∃ (q : Ideal ↑(pushout ((funPhi φ ρ I).app k) ((funA ρ I).map h))) (_ : q.IsPrime),
      IsLocalization q.primeCompl ↑((funB φ ρ I).obj l) := by
  have : IsLocalRing (CommRingCat.of (↑(B.obj l) ⧸ idealB φ ρ I l)) :=
    hBlocalQ φ ρ I hI hAlocal hBlocal hφlocal l
  refine exists_isLocalization_primeCompl_pushout_of_surjective
    (pR := CommRingCat.ofHom (Ideal.Quotient.mk (idealA ρ I k)))
    (pS := CommRingCat.ofHom (Ideal.Quotient.mk (idealB φ ρ I k)))
    (pR' := CommRingCat.ofHom (Ideal.Quotient.mk (idealA ρ I l)))
    (pS' := CommRingCat.ofHom (Ideal.Quotient.mk (idealB φ ρ I l)))
    (φ.naturality h).symm ((funPhi φ ρ I).naturality h).symm rfl rfl rfl rfl
    Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective ?_
    (hBloc h)
  exact Ideal.mk_ker.trans_le (Ideal.map_mono Ideal.mk_ker.ge)

/-- If `N_μ` is the base change of `N_λ` along `B_λ → B_μ`, then `N_μ/I_μ N_μ` is the base change
of `N_λ/I_λ N_λ` along `B_λ/I_λ B_λ → B_μ/I_μ B_μ`. -/
lemma isBaseChange_funN_map
    (hNbc : ∀ ⦃i j : Λ⦄ (h : i ⟶ j),
      letI : Algebra ↑(B.obj i) ↑(B.obj j) := (B.map h).hom.toAlgebra
      letI : Module ↑(B.obj i) ↑(N.obj j) := Module.compHom _ (B.map h).hom
      letI : IsScalarTower ↑(B.obj i) ↑(B.obj j) ↑(N.obj j) :=
        .of_algebraMap_smul fun _ _ ↦ rfl
      IsBaseChange ↑(B.obj j)
        (⟨(N.map h).hom.toAddHom, hsmul h⟩ : ↑(N.obj i) →ₗ[↑(B.obj i)] ↑(N.obj j)))
    ⦃k l : Λ⦄ (h : k ⟶ l) :
    letI _algBB : Algebra (↑(B.obj k) ⧸ idealB φ ρ I k) (↑(B.obj l) ⧸ idealB φ ρ I l) :=
      (qmapB φ ρ I h).toAlgebra
    letI _modBN : Module (↑(B.obj k) ⧸ idealB φ ρ I k)
        (↑(N.obj l) ⧸ (idealB φ ρ I l) • (⊤ : Submodule ↑(B.obj l) ↑(N.obj l))) :=
      Module.compHom _ (qmapB φ ρ I h)
    letI _towBB := tower_of_algebraMap_smul (R₀ := ↑(B.obj k) ⧸ idealB φ ρ I k)
      (S₀ := ↑(B.obj l) ⧸ idealB φ ρ I l)
      (M₀ := ↑(N.obj l) ⧸ (idealB φ ρ I l) • (⊤ : Submodule ↑(B.obj l) ↑(N.obj l)))
      (fun _ _ ↦ rfl)
    IsBaseChange (↑(B.obj l) ⧸ idealB φ ρ I l)
      (⟨((funN φ ρ I mod hsmul).map h).hom.toAddHom,
          fun b m ↦ hsmulQ φ ρ I mod hsmul h b m⟩ :
        (↑(N.obj k) ⧸ (idealB φ ρ I k) • (⊤ : Submodule ↑(B.obj k) ↑(N.obj k)))
          →ₗ[↑(B.obj k) ⧸ idealB φ ρ I k]
          (↑(N.obj l) ⧸ (idealB φ ρ I l) • (⊤ : Submodule ↑(B.obj l) ↑(N.obj l)))) := by
  let algBB : Algebra (↑(B.obj k) ⧸ idealB φ ρ I k) (↑(B.obj l) ⧸ idealB φ ρ I l) :=
    (qmapB φ ρ I h).toAlgebra
  let modBN : Module (↑(B.obj k) ⧸ idealB φ ρ I k)
      (↑(N.obj l) ⧸ (idealB φ ρ I l) • (⊤ : Submodule ↑(B.obj l) ↑(N.obj l))) :=
    Module.compHom _ (qmapB φ ρ I h)
  have towBB := tower_of_algebraMap_smul (R₀ := ↑(B.obj k) ⧸ idealB φ ρ I k)
    (S₀ := ↑(B.obj l) ⧸ idealB φ ρ I l)
    (M₀ := ↑(N.obj l) ⧸ (idealB φ ρ I l) • (⊤ : Submodule ↑(B.obj l) ↑(N.obj l)))
    (fun _ _ ↦ rfl)
  let algBkBl : Algebra ↑(B.obj k) ↑(B.obj l) := (B.map h).hom.toAlgebra
  let modBkNl : Module ↑(B.obj k) ↑(N.obj l) := Module.compHom _ (B.map h).hom
  have : IsScalarTower ↑(B.obj k) ↑(B.obj l) ↑(N.obj l) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower ↑(B.obj k) (↑(B.obj k) ⧸ idealB φ ρ I k) (↑(B.obj l) ⧸ idealB φ ρ I l) :=
    .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower ↑(B.obj k) (↑(B.obj k) ⧸ idealB φ ρ I k)
      (↑(N.obj l) ⧸ (idealB φ ρ I l) • (⊤ : Submodule ↑(B.obj l) ↑(N.obj l))) :=
    .of_algebraMap_smul fun x q ↦ by
      induction q using Submodule.Quotient.induction_on with | _ n => rfl
  exact isBaseChange_quotient _ _ (hNbc h) _ fun _ ↦ rfl

end Data

end DCAG.SpreadingOut.QuotientSystem

/-! ### Flatness of the quotient system -/

open DCAG.SpreadingOut.QuotientSystem in
/-- Let `(A i → B i, N i)` be a directed system as in 00QX, with colimits `R → S` and `M`, and
with the transition maps `A i → A j` local. Let `I ≠ R` be an ideal of `R` and write
`I_k = ρ_k^{-1}(I) ⊆ A k`. If `M/IM` is flat over `R/I`, then for every index `i` there is `j ≥ i`
such that `N j/I_j N j` is flat over `A j/I_j`. -/
theorem Module.Flat.exists_ge_flat_quotient_of_isColimit
    {R S M : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    {Λ : Type u} [Preorder Λ] [Nonempty Λ] [IsDirected Λ (· ≤ ·)]
    {A B : Λ ⥤ CommRingCat.{u}} {φ : A ⟶ B} {N : Λ ⥤ AddCommGrpCat.{u}}
    (mod : ∀ i, Module ↑(B.obj i) ↑(N.obj i))
    (hsmul : ∀ ⦃i j : Λ⦄ (h : i ⟶ j) (b : ↑(B.obj i)) (m : ↑(N.obj i)),
      N.map h (b • m) = B.map h b • N.map h m)
    {ρ : A ⟶ (Functor.const Λ).obj (CommRingCat.of R)}
    {σ : B ⟶ (Functor.const Λ).obj (CommRingCat.of S)}
    {ν : N ⟶ (Functor.const Λ).obj (AddCommGrpCat.of M)}
    (hR : IsColimit (Cocone.mk (CommRingCat.of R) ρ))
    (hS : IsColimit (Cocone.mk (CommRingCat.of S) σ))
    (hM : IsColimit (Cocone.mk (AddCommGrpCat.of M) ν))
    (hφ : ∀ i, φ.app i ≫ σ.app i = ρ.app i ≫ CommRingCat.ofHom (algebraMap R S))
    (hν : ∀ (i : Λ) (b : ↑(B.obj i)) (m : ↑(N.obj i)),
      (ν.app i (b • m) : M) = HSMul.hSMul (α := S) (β := M) (σ.app i b) (ν.app i m))
    (hAlocal : ∀ i, IsLocalRing ↑(A.obj i)) (hBlocal : ∀ i, IsLocalRing ↑(B.obj i))
    (hφlocal : ∀ i, IsLocalHom (φ.app i).hom)
    (hAmaplocal : ∀ ⦃i j : Λ⦄ (h : i ⟶ j), IsLocalHom (A.map h).hom)
    (hAft : ∀ i, Algebra.EssFiniteType ℤ ↑(A.obj i))
    (hφft : ∀ i, (φ.app i).hom.EssFiniteType)
    (hNfin : ∀ i, Module.Finite ↑(B.obj i) ↑(N.obj i))
    (hBloc : ∀ ⦃i j : Λ⦄ (h : i ⟶ j),
      letI := (pushout.desc (B.map h) (φ.app j) (φ.naturality h).symm).hom.toAlgebra
      ∃ (q : Ideal ↑(pushout (φ.app i) (A.map h))) (_ : q.IsPrime),
        IsLocalization q.primeCompl ↑(B.obj j))
    (hNbc : ∀ ⦃i j : Λ⦄ (h : i ⟶ j),
      letI : Algebra ↑(B.obj i) ↑(B.obj j) := (B.map h).hom.toAlgebra
      letI : Module ↑(B.obj i) ↑(N.obj j) := Module.compHom _ (B.map h).hom
      letI : IsScalarTower ↑(B.obj i) ↑(B.obj j) ↑(N.obj j) :=
        .of_algebraMap_smul fun _ _ ↦ rfl
      IsBaseChange ↑(B.obj j)
        (⟨(N.map h).hom.toAddHom, hsmul h⟩ : ↑(N.obj i) →ₗ[↑(B.obj i)] ↑(N.obj j)))
    (I : Ideal R) (hI : I ≠ ⊤)
    (hflat : Module.Flat (R ⧸ I) (M ⧸ (I • (⊤ : Submodule R M))))
    (i : Λ) :
    ∃ j, i ≤ j ∧
      (letI : Module ↑(A.obj j) ↑(N.obj j) := Module.compHom _ (φ.app j).hom
       Module.Flat (↑(A.obj j) ⧸ I.comap (ρ.app j).hom)
         (↑(N.obj j) ⧸ ((I.comap (ρ.app j).hom) • (⊤ : Submodule ↑(A.obj j) ↑(N.obj j))))) := by
  let _ : Module (R ⧸ I) (M ⧸ (I.map (algebraMap R S)) • (⊤ : Submodule S M)) :=
    Module.compHom _ (algebraMap (R ⧸ I) (S ⧸ I.map (algebraMap R S)))
  have : IsScalarTower (R ⧸ I) (S ⧸ I.map (algebraMap R S))
      (M ⧸ (I.map (algebraMap R S)) • (⊤ : Submodule S M)) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Flat (R ⧸ I) (M ⧸ (I.map (algebraMap R S)) • (⊤ : Submodule S M)) :=
    (flat_quotient_map_smul_top_iff (B := S) I).mpr hflat
  let _ := modQ φ ρ I mod hsmul
  obtain ⟨j, hij, hflatj⟩ := Module.Flat.exists_ge_flat_of_isColimit
    (A := funA ρ I) (B := funB φ ρ I) (φ := funPhi φ ρ I) (N := funN φ ρ I mod hsmul)
    (ρ := legA ρ I) (σ := legB φ ρ σ I hφ) (ν := legN φ ρ σ ν I mod hsmul hφ hν)
    (modQ φ ρ I mod hsmul) (fun {a b} h ↦ hsmulQ φ ρ I mod hsmul h)
    (legAIsColimit ρ I hR) (legBIsColimit φ ρ σ I hφ hR hS)
    (legNIsColimit φ ρ σ ν I mod hsmul hφ hν hR hS hM)
    (hphiQ φ ρ σ I hφ) (hnuQ φ ρ σ ν I mod hsmul hφ hν)
    (hAlocalQ ρ I hI hAlocal) (hBlocalQ φ ρ I hI hAlocal hBlocal hφlocal)
    (hphilocalQ φ ρ I hI hAlocal hBlocal hφlocal)
    (fun {k l} h ↦ hAmaplocalQ ρ I hI hAlocal hAmaplocal h)
    (hAftQ ρ I hAft) (hphiftQ φ ρ I hφft) (hNfinQ φ ρ I mod hsmul hNfin)
    (fun {k l} h ↦ isLocalization_funB_map φ ρ I hI hAlocal hBlocal hφlocal hBloc h)
    (fun {k l} h ↦ isBaseChange_funN_map φ ρ I mod hsmul hNbc h)
    i
  refine ⟨j, hij, ?_⟩
  let algAjBj : Algebra ↑(A.obj j) ↑(B.obj j) := (φ.app j).hom.toAlgebra
  let modAjNj : Module ↑(A.obj j) ↑(N.obj j) := Module.compHom _ (φ.app j).hom
  have : IsScalarTower ↑(A.obj j) ↑(B.obj j) ↑(N.obj j) := .of_algebraMap_smul fun _ _ ↦ rfl
  exact (flat_quotient_map_smul_top_iff (B := ↑(B.obj j)) (I.comap (ρ.app j).hom)).mp hflatj
