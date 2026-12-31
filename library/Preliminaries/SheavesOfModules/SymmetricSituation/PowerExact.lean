/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SymmetricSituation/PowerExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SectionwiseShortExact
public import Preliminaries.SheavesOfModules.SymmetricSituation.PowerEpi

/-!
# The exact sequence of symmetric powers of a presentation

## Main definitions

* `PresheafOfModules.symmetricMulPresheaf`: the morphism `N₂ ⊗ Sym^k N₁ ⟶ Sym^{1+k} N₁`, `s ⊗ y ↦
  q(s) y`, of presheaves of modules.
* `SheafOfModules.cokernelSheafifyIso`: if `M₂ ⟶ M₁ ⟶ M ⟶ 0` is exact, then the sheafification of
  the presheaf cokernel is `M`.

## Main results

* `PresheafOfModules.exact_symmetricMulPresheaf_shortComplex`: the sequence `N₂ ⊗ Sym^k N₁ ⟶
  Sym^{1+k} N₁ ⟶ Sym^{1+k} N₀` of presheaves of modules is exact.
* `SheafOfModules.exact_and_epi_symmetricPresentationShortComplex`: Let `M₂ ⟶ M₁ ⟶ M ⟶ 0` be exact.
  Then `M₂ ⊗ Sym^k M₁ ⟶ Sym^{1+k} M₁ ⟶ Sym^{1+k} M ⟶ 0` is exact.

## References

* [Stacks Project, Tag 00DO](https://stacks.math.columbia.edu/tag/00DO)
* [Stacks Project, Tag 01CJ](https://stacks.math.columbia.edu/tag/01CJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite

open scoped TensorProduct

universe v u w a

/-! ### Exactness in the middle, transported along a change of the outer terms -/

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Exactness of `f`, `g` follows from that of `a ≫ f`, `g ≫ e` for an isomorphism `e`. -/
theorem exact_of_exact_precomp_postcomp_iso {X₁ X₁' X₂ X₃ X₃' : C}
    (e : X₁' ⟶ X₁) (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃) (ε : X₃ ⟶ X₃') [IsIso ε]
    (hfg : f ≫ g = 0)
    (hex : (ShortComplex.mk (e ≫ f) (g ≫ ε)
      (by rw [Category.assoc, ← Category.assoc f, hfg, Limits.zero_comp,
        Limits.comp_zero])).Exact) :
    (ShortComplex.mk f g hfg).Exact := by
  have hzero : (e ≫ f) ≫ g ≫ ε = 0 := by
    rw [Category.assoc, ← Category.assoc f, hfg]; simp
  have hL₁ : Epi (kernel.lift (g ≫ ε) (e ≫ f) hzero) :=
    (ShortComplex.exact_iff_epi_kernel_lift (ShortComplex.mk (e ≫ f) (g ≫ ε) hzero)).1 hex
  have hfac : kernel.lift (g ≫ ε) (e ≫ f) hzero ≫ (kernelCompMono g ε).hom =
      e ≫ kernel.lift g f hfg := by
    refine (cancel_mono (kernel.ι g)).mp ?_
    simp
  refine (ShortComplex.exact_iff_epi_kernel_lift (ShortComplex.mk f g hfg)).2 ?_
  have hcomp : Epi (e ≫ kernel.lift g f hfg) := by rw [← hfac]; infer_instance
  exact epi_of_epi e _

/-- Exactness depends only on the two morphisms. -/
theorem exact_of_eq {X₁ X₂ X₃ : C} {f f' : X₁ ⟶ X₂} {g g' : X₂ ⟶ X₃}
    (hf : f = f') (hg : g = g') {z : f ≫ g = 0} {z' : f' ≫ g' = 0}
    (h : (ShortComplex.mk f g z).Exact) : (ShortComplex.mk f' g' z').Exact := by
  subst hf
  subst hg
  exact h

end CategoryTheory.ShortComplex

/-! ### Tag 00DO inside the symmetric algebra -/

namespace SymmetricAlgebra

/-- Over the identity of the ring, `SymmetricAlgebra.mapₛₗ` is `SymPow.symAlgMap`. -/
theorem mapₛₗ_id_apply {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (u : M →ₗ[R] N) (x : SymmetricAlgebra R M) :
    mapₛₗ (RingHom.id R) u x = SymPow.symAlgMap u x :=
  congrFun (congrArg (fun g : SymmetricAlgebra R M →+* SymmetricAlgebra R N ↦ g.toFun)
    (ringHom_ext (f := mapₛₗ (RingHom.id R) u) (g := (SymPow.symAlgMap u).toRingHom)
      (fun r ↦ by rw [mapₛₗ_algebraMap]; exact ((SymPow.symAlgMap u).commutes r).symm)
      (fun m ↦ by rw [mapₛₗ_ι]; exact (SymPow.symAlgMap_ι u m).symm))) x

end SymmetricAlgebra

namespace SymPow

variable {R : Type*} [CommRing R] {M M₁ M₂ : Type*}
  [AddCommGroup M] [Module R M] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂]

/-- The product of elements of degrees `1` and `k` has degree `1 + k`. -/
theorem mul_mem_one_add (k : ℕ) (m : M₁) (y : ↥(symmetricPower k R M₁)) :
    SymmetricAlgebra.ι R M₁ m * (y : SymmetricAlgebra R M₁) ∈
      symmetricPower (1 + k) R M₁ := by
  rw [Nat.add_comm]
  exact mul_mem_succ k m y

/-- Let `M₂ → M₁ → M → 0` be exact.  An element of degree `k + 1` with image zero in `Sym(M)` lies
in the image of `M₂` times `Sym^k(M₁)`. -/
theorem mem_rangeSubmodule_mul_of_symAlgMap_eq_zero (g : M₂ →ₗ[R] M₁) (f : M₁ →ₗ[R] M)
    (hf : Function.Surjective f) (hexact : LinearMap.ker f ≤ LinearMap.range g) (k : ℕ)
    {z : SymmetricAlgebra R M₁} (hz : z ∈ symmetricPower (1 + k) R M₁)
    (hz0 : symAlgMap f z = 0) :
    z ∈ rangeSubmodule g * symmetricPower k R M₁ := by
  rw [Nat.add_comm] at hz
  have hcoeff := (rangeIdeal_degree g (ker_symAlgMap_le_rangeIdeal g f hf hexact hz0)).right k
  have hzeq : (degreeMap z).coeff (k + 1) = z := by
    rw [degreeMap_eq_of_mem (k + 1) z hz, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp
  rwa [hzeq] at hcoeff

end SymPow

/-! ### The sectionwise presentation of a symmetric power -/

namespace PresheafOfModules

section SymMul

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}
  {N₂ N₁ N : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)}

/-- The morphism `N₂ ⊗ Sym^k N₁ ⟶ Sym^{1+k} N₁`, `s ⊗ y ↦ q(s) y`, of presheaves of modules. -/
noncomputable def symmetricMulPresheaf (q : N₂ ⟶ N₁) (k : ℕ) :
    tensorObj N₂ (symPowInt (k : ℤ) N₁) ⟶
      symPowInt (1 + (k : ℤ)) N₁ :=
  tensorMk
    (fun X s y ↦ ⟨SymmetricAlgebra.ι ((O ⋙ forget₂ _ RingCat).obj X) (N₁.obj X)
        (Hom.app q X s) * symPowIntVal y,
      SymPow.mul_mem_one_add k (Hom.app q X s)
        ⟨symPowIntVal y,
          (y : ↥(SymPow.symmetricPowerInt (k : ℤ) ((O ⋙ forget₂ _ RingCat).obj X)
            (N₁.obj X))).2⟩⟩)
    (fun X s s' y ↦ Subtype.ext (by
      change SymmetricAlgebra.ι _ _ (Hom.app q X (s + s')) * _ = _
      rw [map_add, map_add, add_mul]
      rfl))
    (fun X r s y ↦ Subtype.ext (by
      change SymmetricAlgebra.ι _ _ (Hom.app q X (r • s)) * _ = _
      rw [map_smul, map_smul, smul_mul_assoc]
      rfl))
    (fun X s y y' ↦ Subtype.ext (by
      change _ * (symPowIntVal y + symPowIntVal y') = _
      rw [mul_add]
      rfl))
    (fun X r s y ↦ Subtype.ext (by
      change _ * (r • symPowIntVal y) = _
      rw [mul_smul_comm]
      rfl))
    (fun {X Y} f s y ↦ Subtype.ext (by
      change SymmetricAlgebra.mapₛₗ _ (N₁.restrictₛₗ f)
          (SymmetricAlgebra.ι _ _ (Hom.app q X s)
            * symPowIntVal y) = _
      rw [map_mul, SymmetricAlgebra.mapₛₗ_ι, restrictₛₗ_naturality_apply q f s]
      rfl))

/-- The morphism `symmetricMulPresheaf` on a tensor. -/
theorem symPowIntVal_symmetricMulPresheaf_tmul (q : N₂ ⟶ N₁) (k : ℕ) (X : Cᵒᵖ)
    (s : N₂.obj X) (y : (symPowInt (k : ℤ) N₁).obj X) :
    symPowIntVal (Hom.app (symmetricMulPresheaf q k) X (s ⊗ₜ y)) =
      SymmetricAlgebra.ι ((O ⋙ forget₂ _ RingCat).obj X) (N₁.obj X) (Hom.app q X s) *
        symPowIntVal y :=
  congrArg (fun t ↦ symPowIntVal t)
    (tensorMk_tmul _ _ _ _ _ _ X s y)

/-- If `f ≫ g = 0`, then `g (f s) = 0` for every section `s`. -/
private theorem app_app_eq_zero_of_comp_eq_zero (f : N₂ ⟶ N₁) (g : N₁ ⟶ N) (h : f ≫ g = 0)
    (X : Cᵒᵖ) (s : N₂.obj X) : Hom.app g X (Hom.app f X s) = 0 :=
  (comp_app_apply f g X s).symm.trans (congrArg (fun φ : N₂ ⟶ N ↦ Hom.app φ X s) h)

/-- The composition `N₂ ⊗ Sym^k N₁ ⟶ Sym^{1+k} N₁ ⟶ Sym^{1+k} N₀` is zero. -/
theorem symmetricMulPresheaf_comp_pieceMap_eq_zero (q : N₂ ⟶ N₁) (p : N₁ ⟶ N) (k : ℕ)
    (hqp : q ≫ p = 0) :
    symmetricMulPresheaf q k ≫ symmetricAlgebraPieceMap (1 + (k : ℤ)) p = 0 := by
  refine tensorObj_hom_ext (ψ := 0) fun X s y ↦ ?_
  refine symPowIntVal_injective (1 + (k : ℤ)) N ?_
  have h0 := app_app_eq_zero_of_comp_eq_zero q p hqp X s
  have h1 := congrArg (fun t ↦ symPowIntVal t)
    (comp_app_apply (symmetricMulPresheaf q k)
      (symmetricAlgebraPieceMap (1 + (k : ℤ)) p) X (s ⊗ₜ y))
  refine h1.trans ?_
  rw [symPowIntVal_pieceMap,
    symPowIntVal_symmetricMulPresheaf_tmul, map_mul, SymmetricAlgebra.mapₛₗ_ι,
    h0, map_zero, zero_mul]
  rfl

/-- The sequence `N₂ ⊗ Sym^k N₁ ⟶ Sym^{1+k} N₁ ⟶ Sym^{1+k} N₀` of presheaves of modules is exact. -/
theorem exact_symmetricMulPresheaf_shortComplex (q : N₂ ⟶ N₁) (p : N₁ ⟶ N) (k : ℕ)
    (hqp : q ≫ p = 0)
    (hsur : ∀ X : Cᵒᵖ, Function.Surjective (p.app X).hom)
    (hker : ∀ X : Cᵒᵖ, LinearMap.ker (p.app X).hom ≤ LinearMap.range (q.app X).hom) :
    (ShortComplex.mk (symmetricMulPresheaf q k)
      (symmetricAlgebraPieceMap (1 + (k : ℤ)) p)
      (symmetricMulPresheaf_comp_pieceMap_eq_zero q p k hqp)).Exact := by
  refine exact_of_sectionwise _ fun X b ↦ ?_
  have key : ∀ v ∈ SymPow.rangeSubmodule (q.app X).hom *
      SymPow.symmetricPower k ((O ⋙ forget₂ _ RingCat).obj X) (N₁.obj X),
      ∃ t, symPowIntVal (Hom.app (symmetricMulPresheaf q k) X t) = v := by
    intro v hv
    refine Submodule.mul_induction_on hv ?_ ?_
    · rintro m ⟨aa, rfl⟩ n hn
      exact ⟨aa ⊗ₜ ⟨n, hn⟩,
        symPowIntVal_symmetricMulPresheaf_tmul q k X aa ⟨n, hn⟩⟩
    · rintro x y ⟨t, ht⟩ ⟨t', ht'⟩
      exact ⟨t + t', (congrArg symPowIntVal (map_add _ t t')).trans (congrArg₂ (· + ·) ht ht')⟩
  constructor
  · intro hb
    have hbv : SymPow.symAlgMap (p.app X).hom
        (symPowIntVal b) = 0 := by
      have h := congrArg (fun t ↦ symPowIntVal t) hb
      rw [symPowIntVal_pieceMap, SymmetricAlgebra.mapₛₗ_id_apply] at h
      exact h
    obtain ⟨t, ht⟩ := key _ (SymPow.mem_rangeSubmodule_mul_of_symAlgMap_eq_zero
      (q.app X).hom (p.app X).hom (hsur X) (hker X) k
      (b : ↥(SymPow.symmetricPowerInt (1 + (k : ℤ)) ((O ⋙ forget₂ _ RingCat).obj X)
        (N₁.obj X))).2 hbv)
    exact ⟨t, symPowIntVal_injective (1 + (k : ℤ)) N₁ ht⟩
  · rintro ⟨t, rfl⟩
    exact app_app_eq_zero_of_comp_eq_zero _ _
      (symmetricMulPresheaf_comp_pieceMap_eq_zero q p k hqp) X t

end SymMul

end PresheafOfModules

/-! ### The sheafification of a presheaf cokernel -/

namespace SheafOfModules

section Cokernel

open PresheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasSheafify J AddCommGrpCat.{w}]
  {M₂ M₁ M : SheafOfModules.{w} (toRingCat J Osharp)}

/-- The isomorphism `sheafifiedValIso` is natural. -/
theorem map_val_comp_sheafifiedValIso_hom (q : M₂ ⟶ M₁) :
    (PresheafOfModules.sheafification (𝟙 (toRingCat J Osharp).obj)).map q.val ≫
        (sheafifiedValIso J M₁).hom = (sheafifiedValIso J M₂).hom ≫ q :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 (toRingCat J Osharp).obj)).counit.naturality q

/-- The inverse of `sheafifiedValIso` is natural. -/
theorem comp_sheafifiedValIso_inv (q : M₂ ⟶ M₁) :
    q ≫ (sheafifiedValIso J M₁).inv =
      (sheafifiedValIso J M₂).inv ≫
        (PresheafOfModules.sheafification (𝟙 (toRingCat J Osharp).obj)).map q.val := by
  rw [Iso.comp_inv_eq, Category.assoc, map_val_comp_sheafifiedValIso_hom,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

omit [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasSheafify J AddCommGrpCat.{w}] in
/-- If `q ≫ p = 0` for sheaves of modules, then the same holds for presheaves. -/
theorem val_comp_val_eq_zero {q : M₂ ⟶ M₁} {p : M₁ ⟶ M} (hqp : q ≫ p = 0) :
    q.val ≫ p.val = 0 :=
  congrArg SheafOfModules.Hom.val hqp

/-- The morphism from the presheaf cokernel of `q` to `M`. -/
noncomputable def cokernelDescVal {q : M₂ ⟶ M₁} {p : M₁ ⟶ M} (hqp : q ≫ p = 0) :
    cokernel q.val ⟶ M.val :=
  cokernel.desc q.val p.val (val_comp_val_eq_zero hqp)

/-- The morphism from the sheafification of the presheaf cokernel of `q` to `M`. -/
noncomputable def cokernelSheafifyHom {q : M₂ ⟶ M₁} {p : M₁ ⟶ M} (hqp : q ≫ p = 0) :
    (PresheafOfModules.sheafification (𝟙 (toRingCat J Osharp).obj)).obj (cokernel q.val) ⟶ M :=
  (PresheafOfModules.sheafification (𝟙 (toRingCat J Osharp).obj)).map
      (cokernelDescVal hqp) ≫ (sheafifiedValIso J M).hom

/-- The morphism `cokernelSheafifyHom` is compatible with the morphisms from `M₁`. -/
theorem map_cokernelπ_comp_cokernelSheafifyHom {q : M₂ ⟶ M₁} {p : M₁ ⟶ M}
    (hqp : q ≫ p = 0) :
    (PresheafOfModules.sheafification (𝟙 (toRingCat J Osharp).obj)).map (cokernel.π q.val) ≫
        cokernelSheafifyHom hqp = (sheafifiedValIso J M₁).hom ≫ p := by
  rw [cokernelSheafifyHom, ← Category.assoc, ← Functor.map_comp, cokernelDescVal,
    cokernel.π_desc, map_val_comp_sheafifiedValIso_hom]

/-- If `M₂ ⟶ M₁ ⟶ M ⟶ 0` is exact, then the sheafification of the presheaf cokernel is `M`. -/
noncomputable def cokernelSheafifyIso {q : M₂ ⟶ M₁} {p : M₁ ⟶ M} (hqp : q ≫ p = 0)
    [Epi p] (hex : (ShortComplex.mk q p hqp).Exact) :
    (PresheafOfModules.sheafification (𝟙 (toRingCat J Osharp).obj)).obj (cokernel q.val) ≅
      M := by
  have hqz : q ≫ ((sheafifiedValIso J M₁).inv ≫
      (PresheafOfModules.sheafification (𝟙 (toRingCat J Osharp).obj)).map
        (cokernel.π q.val)) = 0 := by
    rw [← Category.assoc, comp_sheafifiedValIso_inv, Category.assoc, ← Functor.map_comp,
      cokernel.condition, Functor.map_zero, Limits.comp_zero]
  have hdq : p ≫ hex.gIsCokernel.desc (CokernelCofork.ofπ _ hqz) =
    (sheafifiedValIso J M₁).inv ≫
      (PresheafOfModules.sheafification (𝟙 (toRingCat J Osharp).obj)).map
        (cokernel.π q.val) := Cofork.IsColimit.π_desc hex.gIsCokernel
  refine ⟨cokernelSheafifyHom hqp, hex.gIsCokernel.desc (CokernelCofork.ofπ _ hqz), ?_, ?_⟩
  · have hepi : Epi ((PresheafOfModules.sheafification (𝟙 (toRingCat J Osharp).obj)).map
      (cokernel.π q.val)) := Functor.map_epi _ _
    refine hepi.left_cancellation _ _ ?_
    rw [← Category.assoc, map_cokernelπ_comp_cokernelSheafifyHom hqp, Category.assoc, hdq,
      ← Category.assoc, Iso.hom_inv_id, Category.id_comp, Category.comp_id]
  · have hp : Epi p := inferInstance
    refine hp.left_cancellation _ _ ?_
    rw [← Category.assoc, hdq, Category.assoc, map_cokernelπ_comp_cokernelSheafifyHom hqp,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp, Category.comp_id]

/-- The isomorphism `cokernelSheafifyIso` is `cokernelSheafifyHom`. -/
@[simp]
theorem cokernelSheafifyIso_hom {q : M₂ ⟶ M₁} {p : M₁ ⟶ M} (hqp : q ≫ p = 0)
    [Epi p] (hex : (ShortComplex.mk q p hqp).Exact) :
    (cokernelSheafifyIso hqp hex).hom = cokernelSheafifyHom hqp := rfl

end Cokernel

/-! ### Symmetric powers of a morphism into a presheaf of modules -/

section PresheafTarget

open PresheafOfModules DCAG.GradedAlgebra

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasSheafify J AddCommGrpCat.{w}]
  {M₁ : SheafOfModules.{w} (toRingCat J Osharp)}
  {N₀ : PresheafOfModules.{w} (toRingCat J Osharp).obj}

/-- The morphisms from the symmetric powers of the sections of `M₁` to the sheafifications of those
of `N₀`. -/
noncomputable def symmetricPresheafFamily (π : M₁.val ⟶ N₀) (n : ℤ) :
    symPowInt n M₁.val ⟶
      sheafifyRestrict (𝟙 (toRingCat J Osharp).obj) (symPowInt n N₀) :=
  symmetricAlgebraPieceMap n π ≫
    sheafifyUnit (𝟙 (toRingCat J Osharp).obj) (symPowInt n N₀)

/-- The morphisms `symmetricPresheafFamily` are multiplicative. -/
theorem symmetricPresheafFamily_mul (π : M₁.val ⟶ N₀) (i j : ℤ) (X : Cᵒᵖ)
    (x : (symPowInt i M₁.val).obj X)
    (y : (symPowInt j M₁.val).obj X) :
    Hom.app (symmetricPresheafFamily π (i + j)) X
        (((symPowIntGradedAlgebra M₁.val).mul i j).app X x y) =
      (((symPowIntGradedAlgebra N₀).sheafify
        (𝟙 (toRingCat J Osharp).obj)).mul i j).app X
          (Hom.app (symmetricPresheafFamily π i) X x)
          (Hom.app (symmetricPresheafFamily π j) X y) := by
  change Hom.app (sheafifyUnit (𝟙 (toRingCat J Osharp).obj) _) X
      (Hom.app (symmetricAlgebraPieceMap (i + j) π) X _) = _
  rw [symmetricAlgebraPieceMap_mul]
  exact ((symPowIntGradedAlgebra N₀).sheafify_mul_unit
    (𝟙 (toRingCat J Osharp).obj) i j X _ _).symm

/-- The morphism `symmetricPresheafFamily` in degree zero sends `1` to `1`. -/
theorem symmetricPresheafFamily_one (π : M₁.val ⟶ N₀) (X : Cᵒᵖ) :
    Hom.app (symmetricPresheafFamily π 0) X
        ((symPowIntGradedAlgebra M₁.val).one.eval X) =
      (((symPowIntGradedAlgebra N₀).sheafify
        (𝟙 (toRingCat J Osharp).obj)).one).eval X := by
  change Hom.app (sheafifyUnit (𝟙 (toRingCat J Osharp).obj) _) X
      (Hom.app (symmetricAlgebraPieceMap 0 π) X
        ((symPowIntOne M₁.val).eval X)) = _
  rw [symmetricAlgebraPieceMap_one]
  exact ((symPowIntGradedAlgebra N₀).sheafify_one_eval
    (𝟙 (toRingCat J Osharp).obj) X).symm

/-- The homomorphism from `Sym(M₁)` to the sheafification of `Sym(N₀)` of a morphism `M₁ ⟶ N₀` of
presheaves of modules. -/
noncomputable def symmetricPresheafHom (π : M₁.val ⟶ N₀) :
    GradedAlgebra.UnitalHom (sheafifiedSymmetricAlgebra J M₁)
      ((symPowIntGradedAlgebra N₀).sheafify (𝟙 (toRingCat J Osharp).obj)) :=
  (DCAG.GradedAlgebra.existsUnique_desc (𝟙 (toRingCat J Osharp).obj)
    (symPowIntGradedAlgebra M₁.val)
    (B := (symPowIntGradedAlgebra N₀).sheafify (𝟙 (toRingCat J Osharp).obj))
    (symmetricPresheafFamily π)
    (symmetricPresheafFamily_mul π) (symmetricPresheafFamily_one π)).choose

/-- The homomorphism `symmetricPresheafHom` on the image of a section. -/
theorem symmetricPresheafHom_unit (π : M₁.val ⟶ N₀) (n : ℤ) (X : Cᵒᵖ)
    (s : (symPowInt n M₁.val).obj X) :
    ((symmetricPresheafHom π).app n).val.app X
        (Hom.app (sheafifyUnit (𝟙 (toRingCat J Osharp).obj)
          (symPowInt n M₁.val)) X s) =
      Hom.app (symmetricPresheafFamily π n) X s :=
  (DCAG.GradedAlgebra.existsUnique_desc (𝟙 (toRingCat J Osharp).obj)
    (symPowIntGradedAlgebra M₁.val)
    (B := (symPowIntGradedAlgebra N₀).sheafify (𝟙 (toRingCat J Osharp).obj))
    (symmetricPresheafFamily π)
    (symmetricPresheafFamily_mul π) (symmetricPresheafFamily_one π)).choose_spec.1 n X s

/-- The homomorphism `symmetricPresheafHom` is the sheafification of the symmetric powers of the
morphism. -/
theorem symmetricPresheafHom_app (π : M₁.val ⟶ N₀) (n : ℤ) :
    (symmetricPresheafHom π).app n =
      (PresheafOfModules.sheafification (𝟙 (toRingCat J Osharp).obj)).map
        (symmetricAlgebraPieceMap n π) := by
  refine PresheafOfModules.sheafification_hom_ext (PresheafOfModules.hom_ext fun X ↦
    ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_))
  change ((symmetricPresheafHom π).app n).val.app X
    (Hom.app (sheafifyUnit (𝟙 (toRingCat J Osharp).obj)
      (symPowInt n M₁.val)) X s) = _
  rw [symmetricPresheafHom_unit]
  exact (PresheafOfModules.unit_naturality_apply (symmetricAlgebraPieceMap n π) X s).symm

/-- The homomorphism `symmetricPresheafHom` in degree one. -/
theorem sheafifiedSymmetricGenerator_comp_symmetricPresheafHom (π : M₁.val ⟶ N₀) :
    sheafifiedSymmetricGenerator J M₁ ≫ (symmetricPresheafHom π).app 1 =
      (sheafifiedValIso J M₁).inv ≫
        (PresheafOfModules.sheafification (𝟙 (toRingCat J Osharp).obj)).map π ≫
          (symPowIntGradedAlgebra N₀).sheafifyGen (𝟙 (toRingCat J Osharp).obj)
            (symPowIntGen N₀) := by
  refine SheafOfModules.Hom.ext (PresheafOfModules.hom_ext fun U ↦
    ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_))
  change ((symmetricPresheafHom π).app 1).val.app U
      ((sheafifiedSymmetricGenerator J M₁).val.app U s) =
    ((symPowIntGradedAlgebra N₀).sheafifyGen (𝟙 (toRingCat J Osharp).obj)
        (symPowIntGen N₀)).val.app U
      (((PresheafOfModules.sheafification (𝟙 (toRingCat J Osharp).obj)).map π).val.app U
        ((sheafifiedValIso J M₁).inv.val.app U s))
  rw [sheafifiedSymmetricGenerator_apply, symmetricPresheafHom_unit,
    sheafifiedValIso_inv_apply]
  change Hom.app (sheafifyUnit (𝟙 (toRingCat J Osharp).obj)
      (symPowInt 1 N₀)) U
      (Hom.app (symmetricAlgebraPieceMap 1 π) U
        (Hom.app (symPowIntGen M₁.val) U s)) = _
  rw [symmetricAlgebraPieceMap_gen, PresheafOfModules.unit_naturality_apply]
  exact ((symPowIntGradedAlgebra N₀).sheafifyGen_unit
    (𝟙 (toRingCat J Osharp).obj) (symPowIntGen N₀) U (Hom.app π U s)).symm

end PresheafTarget

/-! ### The first map after sheafification -/

section Tensor

open PresheafOfModules DCAG.GradedAlgebra

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasSheafify J AddCommGrpCat.{w}]
  {M₂ M₁ : SheafOfModules.{w} (toRingCat J Osharp)}

/-- The tensor product of `M₂` with the morphism from `Sym^k` of the sections of `M₁` to its
sheafification. -/
noncomputable def tensorSymmetricUnit (k : ℤ) :
    tensorObj M₂.val (symPowInt k M₁.val) ⟶
      tensorObj M₂.val ((sheafifiedSymmetricAlgebra J M₁).piece k).val :=
  tensorHom (𝟙 M₂.val)
    (sheafifyUnit (𝟙 (toRingCat J Osharp).obj) (symPowInt k M₁.val))

/-- The morphism from the sheafification of `M₂ ⊗ Sym^k M₁` as presheaves to `M₂ ⊗ Sym^k M₁`. -/
noncomputable def symmetricTensorSheafifyHom (k : ℤ) :
    (PresheafOfModules.sheafification (𝟙 (toRingCat J Osharp).obj)).obj
        (tensorObj M₂.val (symPowInt k M₁.val)) ⟶
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} Osharp).obj M₂).obj
        ((sheafifiedSymmetricAlgebra J M₁).piece k) :=
  ((PresheafOfModules.sheafificationAdjunction
      (𝟙 (toRingCat J Osharp).obj)).homEquiv _ _).symm
    (tensorSymmetricUnit k ≫
      tensorSheafUnit M₂ ((sheafifiedSymmetricAlgebra J M₁).piece k))

/-- The morphism `symmetricTensorSheafifyHom` on a tensor. -/
theorem symmetricTensorSheafifyHom_unit_tmul (k : ℤ) (U : Cᵒᵖ) (s : M₂.val.obj U)
    (y : (symPowInt k M₁.val).obj U) :
    (symmetricTensorSheafifyHom k).val.app U
        (Hom.app (sheafifyUnit (𝟙 (toRingCat J Osharp).obj)
          (tensorObj M₂.val (symPowInt k M₁.val))) U (s ⊗ₜ y)) =
      (tensorSheafUnit M₂ ((sheafifiedSymmetricAlgebra J M₁).piece k)).app U
        (s ⊗ₜ Hom.app (sheafifyUnit (𝟙 (toRingCat J Osharp).obj)
          (symPowInt k M₁.val)) U y) := by
  have h := PresheafOfModules.hom_congr_apply
    (PresheafOfModules.sheafificationAdjunction_unit_comp_homEquiv_symm
      (𝟙 (toRingCat J Osharp).obj)
      (N := ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} Osharp).obj M₂).obj
        ((sheafifiedSymmetricAlgebra J M₁).piece k))
      (tensorSymmetricUnit k ≫
        tensorSheafUnit M₂ ((sheafifiedSymmetricAlgebra J M₁).piece k))) U (s ⊗ₜ y)
  exact h.trans ((PresheafOfModules.comp_app_apply (tensorSymmetricUnit k)
      (tensorSheafUnit M₂ ((sheafifiedSymmetricAlgebra J M₁).piece k)) U (s ⊗ₜ y)).trans
    (congrArg (fun z ↦ (tensorSheafUnit M₂
        ((sheafifiedSymmetricAlgebra J M₁).piece k)).app U z)
      (tensorHom_tmul (𝟙 M₂.val)
        (sheafifyUnit (𝟙 (toRingCat J Osharp).obj)
          (symPowInt k M₁.val)) U s y)))

/-- The multiplication by `q(s)` after `symmetricTensorSheafifyHom` on a tensor. -/
theorem generatorMul_symmetricTensorSheafifyHom_unit_tmul (q : M₂ ⟶ M₁) (k : ℕ) (U : Cᵒᵖ)
    (s : M₂.val.obj U) (y : (symPowInt (k : ℤ) M₁.val).obj U) :
    (symmetricTensorSheafifyHom (k : ℤ) ≫
          GradedAlgebra.generatorMul (q ≫ sheafifiedSymmetricGenerator J M₁)
            (k : ℤ)).val.app U
        (Hom.app (sheafifyUnit (𝟙 (toRingCat J Osharp).obj)
          (tensorObj M₂.val (symPowInt (k : ℤ) M₁.val))) U (s ⊗ₜ y)) =
      Hom.app (sheafifyUnit (𝟙 (toRingCat J Osharp).obj)
          (symPowInt (1 + (k : ℤ)) M₁.val)) U
        (Hom.app (symmetricMulPresheaf q.val k) U (s ⊗ₜ y)) := by
  refine (SheafOfModules.comp_val_app_apply (symmetricTensorSheafifyHom (k : ℤ))
    (GradedAlgebra.generatorMul (q ≫ sheafifiedSymmetricGenerator J M₁) (k : ℤ)) U _).trans ?_
  refine (congrArg (fun t ↦ (GradedAlgebra.generatorMul
      (q ≫ sheafifiedSymmetricGenerator J M₁) (k : ℤ)).val.app U t)
    (symmetricTensorSheafifyHom_unit_tmul (k : ℤ) U s y)).trans ?_
  refine (GradedAlgebra.generatorMul_unit (q ≫ sheafifiedSymmetricGenerator J M₁)
    (k : ℤ) U s _).trans ?_
  rw [SheafOfModules.comp_val_app_apply, sheafifiedSymmetricGenerator_apply]
  refine ((symPowIntGradedAlgebra M₁.val).sheafify_mul_unit
    (𝟙 (toRingCat J Osharp).obj) 1 (k : ℤ) U
    (Hom.app (symPowIntGen M₁.val) U (Hom.app q.val U s)) y).trans ?_
  refine congrArg (fun t ↦ Hom.app (sheafifyUnit (𝟙 (toRingCat J Osharp).obj)
    (symPowInt (1 + (k : ℤ)) M₁.val)) U t) ?_
  refine (symPowIntVal_injective (1 + (k : ℤ)) M₁.val ?_).symm
  rw [symPowIntVal_symmetricMulPresheaf_tmul,
    symPowIntGradedAlgebra_mul, symPowIntVal_mul,
    symPowIntVal_gen]

/-- The sheafification of `symmetricMulPresheaf` is the multiplication `M₂ ⊗ Sym^k M₁ ⟶ Sym^{1+k}
M₁`. -/
theorem map_symmetricMulPresheaf_eq (q : M₂ ⟶ M₁) (k : ℕ) :
    (PresheafOfModules.sheafification (𝟙 (toRingCat J Osharp).obj)).map
        (symmetricMulPresheaf q.val k) =
      symmetricTensorSheafifyHom (k : ℤ) ≫
        GradedAlgebra.generatorMul (q ≫ sheafifiedSymmetricGenerator J M₁) (k : ℤ) := by
  refine PresheafOfModules.sheafification_hom_ext (PresheafOfModules.tensorObj_hom_ext
    fun U s y ↦ ?_)
  change ((PresheafOfModules.sheafification (𝟙 (toRingCat J Osharp).obj)).map
      (symmetricMulPresheaf q.val k)).val.app U
      (Hom.app (sheafifyUnit (𝟙 (toRingCat J Osharp).obj)
        (tensorObj M₂.val (symPowInt (k : ℤ) M₁.val))) U (s ⊗ₜ y)) =
    (symmetricTensorSheafifyHom (k : ℤ) ≫
      GradedAlgebra.generatorMul (q ≫ sheafifiedSymmetricGenerator J M₁)
        (k : ℤ)).val.app U
      (Hom.app (sheafifyUnit (𝟙 (toRingCat J Osharp).obj)
        (tensorObj M₂.val (symPowInt (k : ℤ) M₁.val))) U (s ⊗ₜ y))
  exact (PresheafOfModules.unit_naturality_apply (α := 𝟙 (toRingCat J Osharp).obj)
      (symmetricMulPresheaf q.val k) U (s ⊗ₜ y)).trans
    (generatorMul_symmetricTensorSheafifyHom_unit_tmul q k U s y).symm

end Tensor

/-! ### Exactness at the middle term -/

section Exact

open PresheafOfModules DCAG.GradedAlgebra

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasSheafify J AddCommGrpCat.{w}]
  {M₂ M₁ M : SheafOfModules.{w} (toRingCat J Osharp)}

/-- The symmetric power of the sheafification of the presheaf cokernel of `q` is that of `M`. -/
noncomputable def symmetricCokernelPieceIso {q : M₂ ⟶ M₁} {p : M₁ ⟶ M} (hqp : q ≫ p = 0)
    [Epi p] (hex : (ShortComplex.mk q p hqp).Exact) (n : ℤ) :
    ((symPowIntGradedAlgebra (cokernel q.val)).sheafify
        (𝟙 (toRingCat J Osharp).obj)).piece n ≅
      (sheafifiedSymmetricAlgebra J M).piece n :=
  (GradedAlgebra.isSymmetricAlgebra_ofIso (cokernelSheafifyIso hqp hex).symm
    (PresheafOfModules.isSymmetricAlgebra_sheafify_symmetricAlgebra
      (𝟙 (toRingCat J Osharp).obj) (cokernel q.val))).pieceIso
    (isSymmetricAlgebra_sheafifiedSymmetricAlgebra J M) n

/-- The sheafification of `Sym^n M₁ ⟶ Sym^n(coker q)` is `Sym^n M₁ ⟶ Sym^n M`. -/
theorem map_symmetricAlgebraPieceMap_comp_symmetricCokernelPieceIso
    {q : M₂ ⟶ M₁} {p : M₁ ⟶ M} (hqp : q ≫ p = 0) [Epi p]
    (hex : (ShortComplex.mk q p hqp).Exact) (n : ℤ) :
    (PresheafOfModules.sheafification (𝟙 (toRingCat J Osharp).obj)).map
          (symmetricAlgebraPieceMap n (cokernel.π q.val)) ≫
        (symmetricCokernelPieceIso hqp hex n).hom = (symmetricDescHom J p).app n := by
  have hA'e := GradedAlgebra.isSymmetricAlgebra_ofIso (cokernelSheafifyIso hqp hex).symm
    (PresheafOfModules.isSymmetricAlgebra_sheafify_symmetricAlgebra
      (𝟙 (toRingCat J Osharp).obj) (cokernel q.val))
  set Ξ := hA'e.isUniversal.desc (sheafifiedSymmetricAlgebra J M)
    (sheafifiedSymmetricGenerator J M)
    (isSymmetricAlgebra_sheafifiedSymmetricAlgebra J M).isUniversal.1 with hΞ
  have hι' : (symPowIntGradedAlgebra (cokernel q.val)).sheafifyGen
        (𝟙 (toRingCat J Osharp).obj) (symPowIntGen (cokernel q.val)) ≫ Ξ.app 1 =
      cokernelSheafifyHom hqp ≫ sheafifiedSymmetricGenerator J M :=
    (Iso.inv_comp_eq (cokernelSheafifyIso hqp hex)).mp ((Category.assoc _ _ _).symm.trans
      (hA'e.isUniversal.desc_extends _ _ _))
  have hg : sheafifiedSymmetricGenerator J M₁ ≫
      ((symmetricPresheafHom (cokernel.π q.val)).comp Ξ).app 1 =
        p ≫ sheafifiedSymmetricGenerator J M := by
    rw [GradedAlgebra.UnitalHom.comp_app, ← Category.assoc,
      sheafifiedSymmetricGenerator_comp_symmetricPresheafHom, Category.assoc, Category.assoc,
      hι', ← Category.assoc ((PresheafOfModules.sheafification
        (𝟙 (toRingCat J Osharp).obj)).map (cokernel.π q.val)),
      map_cokernelπ_comp_cokernelSheafifyHom hqp, Category.assoc, ← Category.assoc,
      Iso.inv_hom_id, Category.id_comp]
  have hfinal := (isSymmetricAlgebra_sheafifiedSymmetricAlgebra J M₁).isUniversal.descComp_unique
    p (sheafifiedSymmetricGenerator J M)
    (GradedAlgebra.pairwiseCommutes_comp p
      (isSymmetricAlgebra_sheafifiedSymmetricAlgebra J M).isUniversal.1) hg
  have happ := congrArg (fun h : GradedAlgebra.UnitalHom (sheafifiedSymmetricAlgebra J M₁)
      (sheafifiedSymmetricAlgebra J M) => h.app n) hfinal
  rw [GradedAlgebra.UnitalHom.comp_app, symmetricPresheafHom_app] at happ
  rw [symmetricDescHom_eq_descComp]
  exact happ

omit [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasSheafify J AddCommGrpCat.{w}] in
/-- The kernel of `M₁(X) ⟶ (coker q)(X)` is contained in the image of `q`. -/
private theorem ker_cokernelπ_app_le {N₁ N₂ : PresheafOfModules.{w} (toRingCat J Osharp).obj}
    (q : N₂ ⟶ N₁) (X : Cᵒᵖ) :
    LinearMap.ker ((cokernel.π q).app X).hom ≤ LinearMap.range (q.app X).hom := by
  have h : (ShortComplex.mk q (cokernel.π q) (cokernel.condition q)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel q)
  have h2 := h.map (PresheafOfModules.evaluation.{w} (toRingCat J Osharp).obj X)
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker] at h2
  exact h2.ge

/-- The sequence `M₂ ⊗ Sym^k M₁ ⟶ Sym^{1+k} M₁ ⟶ Sym^{1+k} M` is exact in the middle. -/
theorem exact_symmetricPresentationShortComplex (q : M₂ ⟶ M₁) (p : M₁ ⟶ M)
    (hqp : q ≫ p = 0) [Epi p] (hex : (ShortComplex.mk q p hqp).Exact)
    (k n : ℤ) (hk : 0 ≤ k) (hn : 1 + k = n) :
    (GradedAlgebra.symmetricPresentationShortComplex
      (isSymmetricAlgebra_sheafifiedSymmetricAlgebra J M₁)
      (isSymmetricAlgebra_sheafifiedSymmetricAlgebra J M).isUniversal.1
      q p hqp k n hn).Exact := by
  obtain ⟨k₀, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  subst hn
  have hSheaf := (PresheafOfModules.exact_symmetricMulPresheaf_shortComplex q.val
    (cokernel.π q.val) k₀ (cokernel.condition q.val) (fun X ↦
      (ModuleCat.epi_iff_surjective _).1 ((PresheafOfModules.evaluation.{w} _ X).map_epi _))
    (ker_cokernelπ_app_le q.val)).map
      (PresheafOfModules.sheafification.{w} (𝟙 (toRingCat J Osharp).obj))
  have hfg : GradedAlgebra.generatorMul (q ≫ sheafifiedSymmetricGenerator J M₁) (k₀ : ℤ) ≫
      (symmetricDescHom J p).app (1 + (k₀ : ℤ)) =
        (HasZeroMorphisms.zero
          (C := SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} Osharp))
          _ _).zero := by
    rw [symmetricDescHom_eq_descComp]
    exact GradedAlgebra.generatorMul_comp_descComp_eq_zero
      (isSymmetricAlgebra_sheafifiedSymmetricAlgebra J M₁).isUniversal q p _ hqp (k₀ : ℤ)
  refine ShortComplex.exact_of_eq (z := hfg) (Category.comp_id _).symm
    (congrArg (fun h : GradedAlgebra.UnitalHom (sheafifiedSymmetricAlgebra J M₁)
      (sheafifiedSymmetricAlgebra J M) => h.app (1 + (k₀ : ℤ)))
      (symmetricDescHom_eq_descComp J p)) ?_
  refine ShortComplex.exact_of_exact_precomp_postcomp_iso (symmetricTensorSheafifyHom (k₀ : ℤ))
    (GradedAlgebra.generatorMul (q ≫ sheafifiedSymmetricGenerator J M₁) (k₀ : ℤ))
    ((symmetricDescHom J p).app (1 + (k₀ : ℤ)))
    (symmetricCokernelPieceIso hqp hex (1 + (k₀ : ℤ))).inv hfg ?_
  have hg2 : (PresheafOfModules.sheafification (𝟙 (toRingCat J Osharp).obj)).map
        (symmetricAlgebraPieceMap (1 + (k₀ : ℤ)) (cokernel.π q.val)) =
      (symmetricDescHom J p).app (1 + (k₀ : ℤ)) ≫
        (symmetricCokernelPieceIso hqp hex (1 + (k₀ : ℤ))).inv :=
    (Iso.eq_comp_inv (symmetricCokernelPieceIso hqp hex (1 + (k₀ : ℤ)))).mpr
      (map_symmetricAlgebraPieceMap_comp_symmetricCokernelPieceIso hqp hex _)
  exact ShortComplex.exact_of_eq (map_symmetricMulPresheaf_eq q k₀) hg2 hSheaf

/-- Let `M₂ ⟶ M₁ ⟶ M ⟶ 0` be exact.  Then `M₂ ⊗ Sym^k M₁ ⟶ Sym^{1+k} M₁ ⟶ Sym^{1+k} M ⟶ 0` is exact.
-/
@[stacks 01CJ "symmetric powers"]
theorem exact_and_epi_symmetricPresentationShortComplex (q : M₂ ⟶ M₁) (p : M₁ ⟶ M)
    (hqp : q ≫ p = 0) [Epi p] (hex : (ShortComplex.mk q p hqp).Exact)
    (k n : ℤ) (hk : 0 ≤ k) (hn : 1 + k = n) :
    (GradedAlgebra.symmetricPresentationShortComplex
        (isSymmetricAlgebra_sheafifiedSymmetricAlgebra J M₁)
        (isSymmetricAlgebra_sheafifiedSymmetricAlgebra J M).isUniversal.1
        q p hqp k n hn).Exact ∧
      Epi (GradedAlgebra.symmetricPresentationShortComplex
        (isSymmetricAlgebra_sheafifiedSymmetricAlgebra J M₁)
        (isSymmetricAlgebra_sheafifiedSymmetricAlgebra J M).isUniversal.1
        q p hqp k n hn).g :=
  ⟨exact_symmetricPresentationShortComplex q p hqp hex k n hk hn,
    epi_descComp_app_symmetric J p n⟩

end Exact

end SheafOfModules

end
