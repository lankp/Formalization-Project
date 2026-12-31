/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/TorAmplitude/FlatRepresentative.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DerivedCategories.Resolution.ProjectiveResolution.KProjective
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Mathlib.CategoryTheory.Abelian.Pseudoelements
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.Flat.Equalizer
public import Preliminaries.DerivedCategories.Resolution.ProjectiveResolution.BoundedAbove
public import Preliminaries.MoreOnAlgebra.KFlat.Bifunctor
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Basic
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Defs
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Termwise
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Termwise Tor amplitude with independent ring and module universes

Let `K` be a complex of flat `R`-modules with `H^i(K ⊗ M) = 0` for every module `M` and
`i ∉ [a, b]`.  Then `Coker(d_K^{a-1})` is flat.  The ring and the modules are in independent
universes.

## Main definitions

* `DCAG.TorAmplitude.tensorRightMixed`: tensoring by a module whose carrier universe is
  unrelated to that of its argument.
* `DCAG.TorAmplitude.tensorComplex`: the termwise tensor product `K ⊗ M`.
* `DCAG.TorAmplitude.IsComplexOfFlats`: termwise flatness of a complex.
* `DCAG.TorAmplitude.HasTorAmplitudeIn`: vanishing of `Hⁱ(K ⊗ M)` outside `[a, b]`, for
  every test module in a universe containing both the ring and the carriers of `K`.

## Main results

* `DCAG.TorAmplitude.cokernel_flat_of_termwise_torAmplitude`: a complex of flat modules
  with termwise Tor amplitude in `[a, b]` has flat cokernel in degree `a`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Limits

namespace DCAG.TorAmplitude

universe u v w

variable {R : Type u} [CommRing R]

/-- Tensoring a module in one universe with a fixed module in another universe. -/
def tensorRightMixed (M : ModuleCat.{w} R) :
    ModuleCat.{v} R ⥤ ModuleCat.{max v w} R where
  obj X := ModuleCat.of R (TensorProduct R (X : Type v) (M : Type w))
  map f := ModuleCat.ofHom (f.hom.rTensor M)
  map_id := by
    intro X
    ext
    simp [ModuleCat.hom_id, LinearMap.rTensor_id]
  map_comp := by
    intro X Y Z f g
    ext
    simp [ModuleCat.hom_comp, LinearMap.rTensor_comp]

/-- The functor `tensorRightMixed M`, given by `X ↦ X ⊗[R] M`, is additive. -/
instance tensorRightMixed_additive (M : ModuleCat.{w} R) : (tensorRightMixed M).Additive where
  map_add {_ _ f g} := congrArg ModuleCat.ofHom (LinearMap.rTensor_add M f.hom g.hom)

/-- The termwise derived tensor product of a bounded above complex of flat modules
`K` with a module `M`: the complex with terms `K^n ⊗ M` and differentials
`d_K^n ⊗ id`. For a bounded above complex of flat modules this represents
`K ⊗^L M`. -/
noncomputable def tensorComplex (K : CochainComplex (ModuleCat.{v} R) ℤ)
    (M : ModuleCat.{w} R) : CochainComplex (ModuleCat.{max v w} R) ℤ :=
  ((tensorRightMixed M).mapHomologicalComplex (ComplexShape.up ℤ)).obj K

/-- A cochain complex `K` is a *complex of flat `R`-modules* if `K^n` is a flat
`R`-module for every `n`. -/
def IsComplexOfFlats (K : CochainComplex (ModuleCat.{v} R) ℤ) : Prop :=
  ∀ n : ℤ, Module.Flat R (K.X n)

/-- The auxiliary termwise Tor-amplitude condition: `H^i(K ⊗ M) = 0` outside
`[a, b]` for every test module `M`. For a bounded above complex of flat modules,
the comparison below derives this from certified derived Tor-amplitude. -/
def HasTorAmplitudeIn (K : CochainComplex (ModuleCat.{v} R) ℤ) (a b : ℤ) : Prop :=
  ∀ (M : ModuleCat.{max u v} R) (i : ℤ), (i < a ∨ b < i) →
    IsZero ((tensorComplex K M).homology i)

/-- Let `g : B →ₗ D` with the *codomain* `D` flat, `Z := range g ⊆ D`, and suppose that for
*every* module `M` the inclusion `Z ↪ D` induces an injection `Z⊗M → D⊗M`
(`rTensor M Z.subtype` injective). Then the cokernel
`coker g = D ⧸ range g` is flat. This is the Tor-free form of: from the SES
`0 → Z → D → D/Z → 0` with `D` flat, `D/Z` is flat iff `Z⊗M → D⊗M` is injective for
all `M` (Stacks Tag 00M5). -/
private theorem flat_quotient_range_of_rTensor_subtype_injective
    {R : Type u} [CommRing R]
    {B : Type v} {D : Type w} [AddCommGroup B] [AddCommGroup D]
    [Module R B] [Module R D] (g : B →ₗ[R] D) [Module.Flat R D]
    (hinj : ∀ (M : Type (max u w)) [AddCommGroup M] [Module R M],
      Function.Injective (LinearMap.rTensor M (LinearMap.range g).subtype)) :
    Module.Flat R (D ⧸ LinearMap.range g) := by
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro N N' _ _ _ _ α hα
  exact lTensor_injective_of_exact_of_exact_of_rTensor_injective
    (LinearMap.exact_subtype_mkQ (LinearMap.range g))
    (Submodule.mkQ_surjective (LinearMap.range g))
    (LinearMap.exact_map_mkQ_range α)
    (Submodule.mkQ_surjective (LinearMap.range α))
    (hinj (N' ⧸ LinearMap.range α))
    (Module.Flat.lTensor_preserves_injective_linearMap α hα)

/-- If the terms of `K` are flat and all termwise tensor products have vanishing
homology outside `[a, b]`, then the cokernel of `d_K^(a-1)` is flat. -/
theorem cokernel_flat_of_termwise_torAmplitude
    (K : CochainComplex (ModuleCat.{v} R) ℤ) (a b : ℤ)
    (hflat : IsComplexOfFlats K)
    (htor : HasTorAmplitudeIn K a b) :
    Module.Flat R (cokernel (K.d (a - 1) a) : ModuleCat.{v} R) := by
  set g : (K.X (a - 1) : Type _) →ₗ[R] (K.X a : Type _) := (K.d (a - 1) a).hom with hg
  have hKa : Module.Flat R (K.X a : Type _) := hflat a
  have hinj : ∀ (M : Type _) [AddCommGroup M] [Module R M],
      Function.Injective (LinearMap.rTensor M (LinearMap.range g).subtype) := by
    intro M _ _
    have key := (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
      (htor (ModuleCat.of R M) (a - 1) (Or.inl (by lia)))
    rw [HomologicalComplex.exactAt_iff,
      CategoryTheory.ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at key
    change Function.Exact
        (LinearMap.rTensor M (K.d ((ComplexShape.up ℤ).prev (a - 1)) (a - 1)).hom)
        (LinearMap.rTensor M (K.d (a - 1) ((ComplexShape.up ℤ).next (a - 1))).hom) at key
    have hnext : ((ComplexShape.up ℤ).next (a - 1)) = a := by rw [CochainComplex.next]; ring
    rw [hnext] at key
    refine Termwise.rTensor_range_subtype_injective_of_exact
      (K.d ((ComplexShape.up ℤ).prev (a - 1)) (a - 1)).hom g ?_ M key
    have hdd := K.d_comp_d ((ComplexShape.up ℤ).prev (a - 1)) (a - 1) a
    rw [hg, ← ModuleCat.hom_comp, hdd, ModuleCat.hom_zero]
  have hflatQ : Module.Flat R ((K.X a : Type _) ⧸ LinearMap.range g) :=
    flat_quotient_range_of_rTensor_subtype_injective g hinj
  exact Module.Flat.of_linearEquiv
    (ModuleCat.cokernelIsoRangeQuotient (K.d (a - 1) a)).toLinearEquiv

/-! ### Flatness of a submodule with flat quotient -/

/-- If `0 → A → B → Q → 0` is exact with `Q` flat, then `A ⊗ N → B ⊗ N` is injective for all `N`. -/
private theorem rTensor_injective_of_exact_of_flat_quotient
    {A B Q : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup Q] [Module R Q] [Module.Flat R Q]
    (i : A →ₗ[R] B) (hi : Function.Injective i) (p : B →ₗ[R] Q)
    (hp : Function.Surjective p) (hexact : Function.Exact i p)
    (N : Type*) [AddCommGroup N] [Module R N] :
    Function.Injective (LinearMap.rTensor N i) :=
  (i.lTensor_inj_iff_rTensor_inj N).1
    (LinearMap.lTensor_injective_of_exact_of_flat p hp i hi hexact N)

/-- In a short exact sequence `0 → A → B → Q → 0` of `R`-modules with `B` and `Q` both flat, the
submodule `A` is flat too. Because `Q` is flat, `A` is pure in `B`, so `A ⊗ N → B ⊗ N` is injective
for every `N`; composing the injection `A ⊗ N' → B ⊗ N'` with `A ⊗ α` for an injection
`α : N → N'` therefore gives the same map as the injection `A ⊗ N → B ⊗ N` followed by the
injection `B ⊗ α`, and injectivity of `A ⊗ α` follows. -/
private theorem flat_of_flat_of_flat_quotient
    {A B Q : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup Q] [Module R Q] [Module.Flat R B] [Module.Flat R Q]
    (i : A →ₗ[R] B) (hi : Function.Injective i) (p : B →ₗ[R] Q)
    (hp : Function.Surjective p) (hexact : Function.Exact i p) :
    Module.Flat R A := by
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro N N' _ _ _ _ α hα
  have hiN := rTensor_injective_of_exact_of_flat_quotient i hi p hp hexact N
  have hαB : Function.Injective (LinearMap.lTensor B α) :=
    Module.Flat.lTensor_preserves_injective_linearMap α hα
  have hmap : Function.Injective (TensorProduct.map i α) := by
    rw [← LinearMap.lTensor_comp_rTensor]
    exact hαB.comp hiN
  rw [← LinearMap.rTensor_comp_lTensor] at hmap
  exact Function.Injective.of_comp hmap

/-! ### Acyclicity is preserved by termwise tensoring -/

/-- Exactness of the tensored complex gives vanishing of its homology. -/
private theorem homology_tensorComplex_isZero_of_exact {C : CochainComplex (ModuleCat.{v} R) ℤ}
    {M : ModuleCat.{w} R} {n : ℤ}
    (hExT : ∀ m : ℤ, Function.Exact (LinearMap.rTensor (M : Type w) (C.d m (m + 1)).hom)
      (LinearMap.rTensor (M : Type w) (C.d (m + 1) (m + 1 + 1)).hom)) :
    IsZero (HomologicalComplex.homology (tensorComplex C M) n) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, n = m + 1 := ⟨n - 1, by ring⟩
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' (tensorComplex C M) m (m + 1) (m + 1 + 1)
      (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ rfl),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  exact hExT m

/-- Tensoring with the module keeps the complex exact. -/
private theorem exact_rTensor_d {C : CochainComplex (ModuleCat.{v} R) ℤ} {M : ModuleCat.{w} R}
    (hmem : ∀ (m : ℤ) (x : (C.X m : Type v)), (C.d m (m + 1)).hom x ∈ LinearMap.ker (C.d (m + 1)
      (m + 1 + 1)).hom)
    (hqsurj : ∀ m : ℤ, Function.Surjective ((fun m ↦ ((C.d m (m + 1)).hom).codRestrict _ (hmem m))
      m))
    (hqexact : ∀ m : ℤ, Function.Exact (LinearMap.ker (C.d m (m + 1)).hom).subtype ((fun m ↦ ((C.d
      m (m + 1)).hom).codRestrict _ (hmem m)) m))
    (hpure : ∀ m : ℤ, Function.Injective (LinearMap.rTensor (M : Type w) (LinearMap.ker (C.d m (m
      + 1)).hom).subtype)) (m : ℤ) :
    Function.Exact (LinearMap.rTensor (M : Type w) (C.d m (m + 1)).hom)
      (LinearMap.rTensor (M : Type w) (C.d (m + 1) (m + 1 + 1)).hom) := by
  let q : ∀ m : ℤ, (C.X m : Type v) →ₗ[R] LinearMap.ker (C.d (m + 1) (m + 1 + 1)).hom := fun m ↦
    ((C.d m (m + 1)).hom).codRestrict _ (hmem m)
  rw [LinearMap.exact_iff]
  have hfac : ∀ k : ℤ, (C.d k (k + 1)).hom
      = (LinearMap.ker (C.d (k + 1) (k + 1 + 1)).hom).subtype ∘ₗ q k := fun k ↦ rfl
  have hker : LinearMap.ker
      (LinearMap.rTensor (M : Type w) (C.d (m + 1) (m + 1 + 1)).hom)
      = LinearMap.ker (LinearMap.rTensor (M : Type w) (q (m + 1))) := by
    rw [hfac (m + 1), LinearMap.rTensor_comp]
    exact LinearMap.ker_comp_of_ker_eq_bot _
      (LinearMap.ker_eq_bot.2 (hpure (m + 1 + 1)))
  have hright : Function.Exact
      (LinearMap.rTensor (M : Type w)
        (LinearMap.ker (C.d (m + 1) (m + 1 + 1)).hom).subtype)
      (LinearMap.rTensor (M : Type w) (q (m + 1))) :=
    rTensor_exact (M : Type w) (hqexact (m + 1)) (hqsurj (m + 1))
  have hrange : LinearMap.range (LinearMap.rTensor (M : Type w) (C.d m (m + 1)).hom)
      = LinearMap.range (LinearMap.rTensor (M : Type w)
        (LinearMap.ker (C.d (m + 1) (m + 1 + 1)).hom).subtype) := by
    rw [hfac m, LinearMap.rTensor_comp]
    exact LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.2 (LinearMap.rTensor_surjective _ (hqsurj m)))
  rw [hker, hrange, ← LinearMap.exact_iff]
  exact hright

/-- The kernels of the differentials are flat. -/
private theorem flat_ker_d_of_acyclic {C : CochainComplex (ModuleCat.{v} R) ℤ} (d : ℤ)
    (hflat : IsComplexOfFlats C) [C.IsStrictlyLE d]
    {q : ∀ m : ℤ, (C.X m : Type v) →ₗ[R] LinearMap.ker (C.d (m + 1) (m + 1 + 1)).hom}
    (hqsurj : ∀ m : ℤ, Function.Surjective (q m))
    (hqexact : ∀ m : ℤ, Function.Exact (LinearMap.ker (C.d m (m + 1)).hom).subtype (q m)) :
    ∀ m : ℤ, Module.Flat R (LinearMap.ker (C.d m (m + 1)).hom) := by
  have hvanish : ∀ m : ℤ, d < m →
      Module.Flat R (LinearMap.ker (C.d m (m + 1)).hom) := by
    intro m hm
    have : Subsingleton (C.X m) :=
      ModuleCat.isZero_iff_subsingleton.mp (C.isZero_of_isStrictlyLE d m hm)
    have : Subsingleton (LinearMap.ker (C.d m (m + 1)).hom) :=
      ⟨fun _ _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩
    infer_instance
  have key : ∀ (k : ℕ) (m : ℤ), d + 1 - m ≤ (k : ℤ) →
      Module.Flat R (LinearMap.ker (C.d m (m + 1)).hom) := by
    intro k
    induction k with
    | zero => exact fun m hm ↦ hvanish m (by lia)
    | succ k ih =>
        intro m hm
        by_cases hdm : d < m
        · exact hvanish m hdm
        · have hQ : Module.Flat R (LinearMap.ker (C.d (m + 1) (m + 1 + 1)).hom) :=
            ih (m + 1) (by lia)
          have hB : Module.Flat R (C.X m : Type v) := hflat m
          exact flat_of_flat_of_flat_quotient _ Subtype.val_injective (q m)
            (hqsurj m) (hqexact m)
  exact fun m ↦ key (d + 1 - m).toNat m (by lia)

/-- The complex is exact. -/
private theorem range_d_eq_ker_d {C : CochainComplex (ModuleCat.{v} R) ℤ}
    (hC : ∀ m : ℤ, IsZero (C.homology m)) (m : ℤ) :
    LinearMap.range (C.d m (m + 1)).hom = LinearMap.ker (C.d (m + 1) (m + 1 + 1)).hom := by
  have h : C.ExactAt (m + 1) :=
    (HomologicalComplex.exactAt_iff_isZero_homology C (m + 1)).2 (hC (m + 1))
  rw [HomologicalComplex.exactAt_iff' C m (m + 1) (m + 1 + 1)
      (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ rfl),
    ShortComplex.moduleCat_exact_iff_range_eq_ker] at h
  exact h

/-- A bounded above acyclic complex of flat modules stays acyclic after termwise tensoring.
This is the flat analogue of K-projectivity, and it is the only input needed to compare the
termwise tensor product of two representatives of the same object of the derived category. See also
[EGA, IV 2.1.10], [SGA, 4 V 1.2]. -/
theorem isZero_homology_tensorComplex_of_acyclic
    (C : CochainComplex (ModuleCat.{v} R) ℤ) (d : ℤ) (hd : C.IsStrictlyLE d)
    (hflat : IsComplexOfFlats C) (hC : ∀ m : ℤ, IsZero (C.homology m))
    (M : ModuleCat.{w} R) (n : ℤ) :
    IsZero ((tensorComplex C M).homology n) := by
  have := hd
  have hmem : ∀ (m : ℤ) (x : (C.X m : Type v)),
      (C.d m (m + 1)).hom x ∈ LinearMap.ker (C.d (m + 1) (m + 1 + 1)).hom :=
    fun m x ↦ (range_d_eq_ker_d hC) m ▸ LinearMap.mem_range_self _ x
  set q : ∀ m : ℤ, (C.X m : Type v) →ₗ[R] LinearMap.ker (C.d (m + 1) (m + 1 + 1)).hom :=
    fun m ↦ ((C.d m (m + 1)).hom).codRestrict _ (hmem m) with hq
  have hqsurj : ∀ m : ℤ, Function.Surjective (q m) := by
    intro m y
    obtain ⟨x, hx⟩ : (y : (C.X (m + 1) : Type v)) ∈ LinearMap.range (C.d m (m + 1)).hom :=
      ((range_d_eq_ker_d hC) m).symm ▸ y.2
    exact ⟨x, Subtype.ext hx⟩
  have hqexact : ∀ m : ℤ,
      Function.Exact (LinearMap.ker (C.d m (m + 1)).hom).subtype (q m) := by
    intro m
    rw [LinearMap.exact_iff, hq]
    simp only [LinearMap.ker_codRestrict, Submodule.range_subtype]
  have hZflat : ∀ m : ℤ, Module.Flat R (LinearMap.ker (C.d m (m + 1)).hom) :=
    flat_ker_d_of_acyclic d hflat hqsurj hqexact
  have hpure : ∀ m : ℤ, Function.Injective
      (LinearMap.rTensor (M : Type w) (LinearMap.ker (C.d m (m + 1)).hom).subtype) := by
    intro m
    have := hZflat (m + 1)
    exact rTensor_injective_of_exact_of_flat_quotient _ Subtype.val_injective (q m)
      (hqsurj m) (hqexact m) (M : Type w)
  exact homology_tensorComplex_isZero_of_exact (exact_rTensor_d hmem hqsurj hqexact hpure)

/-! ### Comparison of two bounded above flat representatives -/

section Comparison

attribute [local instance] HasDerivedCategory.standard

/-- A product of two flat modules is flat. -/
private theorem flat_prod {A B : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [Module.Flat R A] [Module.Flat R B] :
    Module.Flat R (A × B) := by
  rw [Module.Flat.iff_rTensor_preserves_injective_linearMap]
  intro N N' _ _ _ _ α hα
  have hcomm : (TensorProduct.prodRight R R N' A B).toLinearMap ∘ₗ
        LinearMap.rTensor (A × B) α
      = (LinearMap.rTensor A α).prodMap (LinearMap.rTensor B α) ∘ₗ
        (TensorProduct.prodRight R R N A B).toLinearMap := by
    refine TensorProduct.ext' fun n ab ↦ ?_
    simp
  intro x y hxy
  have hx := LinearMap.congr_fun hcomm x
  have hy := LinearMap.congr_fun hcomm y
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearMap.prodMap_apply] at hx hy
  have key : (LinearMap.rTensor A α ((TensorProduct.prodRight R R N A B) x).1,
        LinearMap.rTensor B α ((TensorProduct.prodRight R R N A B) x).2)
      = (LinearMap.rTensor A α ((TensorProduct.prodRight R R N A B) y).1,
        LinearMap.rTensor B α ((TensorProduct.prodRight R R N A B) y).2) := by
    rw [← hx, ← hy, hxy]
  refine (TensorProduct.prodRight R R N A B).injective (Prod.ext_iff.2 ⟨?_, ?_⟩)
  · exact Module.Flat.rTensor_preserves_injective_linearMap (M := A) α hα
      (congrArg Prod.fst key)
  · exact Module.Flat.rTensor_preserves_injective_linearMap (M := B) α hα
      (congrArg Prod.snd key)

/-- Termwise tensoring preserves quasi-isomorphisms of bounded above complexes of flat
modules. The mapping cone of such a quasi-isomorphism is a bounded above acyclic complex of
flat modules, hence stays acyclic after tensoring; since an additive functor commutes with
mapping cones, the tensored morphism has an acyclic mapping cone as well. See also
[EGA, 0 11.9.3]. -/
@[ega "III 6.10.3" "Remark 6.10.3(ii)"]
theorem quasiIso_mapHomologicalComplex_map_of_flat
    {F G : CochainComplex (ModuleCat.{v} R) ℤ} (dF dG : ℤ)
    (hF : F.IsStrictlyLE dF) (hG : G.IsStrictlyLE dG)
    (hFflat : IsComplexOfFlats F) (hGflat : IsComplexOfFlats G)
    (f : F ⟶ G) (hf : QuasiIso f) (M : ModuleCat.{w} R) :
    QuasiIso (((tensorRightMixed M).mapHomologicalComplex (ComplexShape.up ℤ)).map f) := by
  have := hF
  have := hG
  have hCacyclic : (CochainComplex.mappingCone f).Acyclic :=
    (CochainComplex.KFlatBifunctor.quasiIso_iff_acyclic_mappingCone f).1 hf
  have hCle : (CochainComplex.mappingCone f).IsStrictlyLE (max (dF - 1) dG) := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    rw [CochainComplex.mappingCone.isZero_X_iff]
    exact ⟨F.isZero_of_isStrictlyLE dF (i + 1) (by lia),
      G.isZero_of_isStrictlyLE dG i (by lia)⟩
  have hCflat : IsComplexOfFlats (CochainComplex.mappingCone f) := by
    intro i
    have h1 : Module.Flat R (F.X (i + 1) : Type v) := hFflat (i + 1)
    have h2 : Module.Flat R (G.X i : Type v) := hGflat i
    have : Module.Flat R ((F.X (i + 1) : Type v) × (G.X i : Type v)) := flat_prod
    exact Module.Flat.of_linearEquiv
      (HomologicalComplex.homotopyCofiber.XIsoBiprod f i (i + 1) (by simp) ≪≫
        ModuleCat.biprodIsoProd _ _).toLinearEquiv
  have hTacyclic : ∀ n : ℤ,
      IsZero ((tensorComplex (CochainComplex.mappingCone f) M).homology n) := fun n ↦
    isZero_homology_tensorComplex_of_acyclic _ _ hCle hCflat
      (fun m ↦ (hCacyclic m).isZero_homology) M n
  have hiso : ((tensorRightMixed M).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (CochainComplex.mappingCone f) ≅ CochainComplex.mappingCone
        (((tensorRightMixed M).mapHomologicalComplex (ComplexShape.up ℤ)).map f) :=
    HomologicalComplex.homotopyCofiber.mapHomologicalComplexObjIso f (tensorRightMixed M)
  rw [CochainComplex.KFlatBifunctor.quasiIso_iff_acyclic_mappingCone]
  intro n
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact (hTacyclic n).of_iso (HomologicalComplex.homologyMapIso hiso n).symm

/-- A complex of flat modules in degrees from `a` to `b` has Tor amplitude in that range. -/
private theorem hasTorAmplitudeIn_of_flat_representative {K E : CochainComplex (ModuleCat.{v} R) ℤ}
    {a b : ℤ} (hflat : IsComplexOfFlats K) (hEflat : IsComplexOfFlats E) (hGE : E.IsStrictlyGE a)
    (hLE : E.IsStrictlyLE b) {d : ℤ} (hKle : K.IsStrictlyLE d)
    {P : CochainComplex.ProjectiveResolutionLE K d}
    (hPle : P.complex.IsStrictlyLE d) (hPflat : IsComplexOfFlats P.complex) (hPqi : QuasiIso P.α)
    {g : P.complex ⟶ E} (hgqi : QuasiIso g) : HasTorAmplitudeIn K a b := by
  have hLE' := hLE
  intro M i hi
  have hEamp : IsZero ((tensorComplex E M).homology i) := by
    have := hGE
    have hz : IsZero (E.X i) := by
      rcases hi with hi | hi
      · exact CochainComplex.isZero_of_isStrictlyGE E a i hi
      · exact CochainComplex.isZero_of_isStrictlyLE E b i hi
    exact ShortComplex.isZero_homology_of_isZero_X₂ _ ((tensorRightMixed M).map_isZero hz)
  have hgT := quasiIso_mapHomologicalComplex_map_of_flat d b hPle hLE' hPflat hEflat g hgqi M
  have hαT := quasiIso_mapHomologicalComplex_map_of_flat d d hPle hKle hPflat hflat P.α hPqi M
  have hpull : ∀ {X Y : CochainComplex (ModuleCat.{v} R) ℤ} (φ : X ⟶ Y),
      QuasiIso (((tensorRightMixed M).mapHomologicalComplex (ComplexShape.up ℤ)).map φ) →
      (IsZero ((tensorComplex X M).homology i) ↔ IsZero ((tensorComplex Y M).homology i)) := by
    exact fun φ hφ ↦ by
      have := (quasiIsoAt_iff_isIso_homologyMap _ i).1 (hφ.quasiIsoAt i)
      let e := asIso (HomologicalComplex.homologyMap
        (((tensorRightMixed M).mapHomologicalComplex (ComplexShape.up ℤ)).map φ) i)
      exact ⟨fun h ↦ h.of_iso e.symm, fun h ↦ h.of_iso e⟩
  exact (hpull P.α hαT).1 ((hpull g hgT).2 hEamp)

/-- Tor amplitude from a flat representative. A bounded above complex of flat modules whose
image in the derived category is isomorphic to a complex of flat modules concentrated in degrees
`[a, b]` has termwise Tor amplitude in `[a, b]`. The comparison goes through a bounded above
projective resolution of the complex, which is K-projective, so the given isomorphism of the
derived category is realized by an actual morphism of complexes. See also [SGA, 4 XVII 4.1.9]. -/
@[sga "6 I 5.1" "(i) ⇒ (ii)"]
theorem termwise_torAmplitude_of_flat_representative [Small.{v} R]
    (K E : CochainComplex (ModuleCat.{v} R) ℤ) (a b : ℤ)
    (hbounded : BoundedAbove K) (hflat : IsComplexOfFlats K)
    (hEflat : IsComplexOfFlats E) (hGE : E.IsStrictlyGE a) (hLE : E.IsStrictlyLE b)
    (e : DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj E) :
    HasTorAmplitudeIn K a b := by
  obtain ⟨d, hd⟩ := hbounded
  have hKle : K.IsStrictlyLE d := (CochainComplex.isStrictlyLE_iff K d).2 hd
  obtain ⟨P, -⟩ := CochainComplex.exists_projectiveResolutionLE_epi d K hKle
  have hPle := P.boundedAbove
  have hPproj : ∀ n : ℤ, Projective (P.complex.X n) := P.projective
  have hPflat : IsComplexOfFlats P.complex := by
    intro n
    have := hPproj n
    infer_instance
  have hPqi : QuasiIso P.α := P.quasiIso
  have : P.complex.IsKProjective := CochainComplex.isKProjective_of_projective P.complex d
  obtain ⟨g, hg⟩ :=
    PseudoCoherence.exists_chainMap_of_isKProjective P.complex E
      (DerivedCategory.Q.map P.α ≫ e.hom)
  have hPαiso : IsIso (DerivedCategory.Q.map P.α) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ P.α).2 hPqi
  have hgqi : QuasiIso g := by
    rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, hg]
    infer_instance
  exact hasTorAmplitudeIn_of_flat_representative hflat hEflat hGE hLE hKle hPle hPflat hPqi hgqi

/-- The flat-cokernel conclusion from a bounded flat representative. If a bounded above
complex `K` of flat modules is isomorphic in the derived category to a complex of flat modules
concentrated in degrees `[a, b]`, then the cokernel of `d_K^{a-1}` is flat. -/
theorem cokernel_flat_of_flat_representative [Small.{v} R]
    (K E : CochainComplex (ModuleCat.{v} R) ℤ) (a b : ℤ)
    (hbounded : BoundedAbove K) (hflat : IsComplexOfFlats K)
    (hEflat : IsComplexOfFlats E) (hGE : E.IsStrictlyGE a) (hLE : E.IsStrictlyLE b)
    (e : DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj E) :
    Module.Flat R (cokernel (K.d (a - 1) a) : ModuleCat.{v} R) :=
  cokernel_flat_of_termwise_torAmplitude K a b hflat
    (termwise_torAmplitude_of_flat_representative K E a b hbounded hflat hEflat hGE hLE e)

end Comparison

end DCAG.TorAmplitude
