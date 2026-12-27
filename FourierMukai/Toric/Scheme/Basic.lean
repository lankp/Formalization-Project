/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.Toric.Scheme.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import FourierMukai.ForMathlib.AlgebraicGeometry.Morphisms.SeparatedOpenCover
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra

/-!
# Basic properties of toric schemes

The affine toric schemes $U_σ$ are compatible with the change of the base ring.  In the toric scheme
$X_Δ$ of a fan the open subschemes $U_σ$ satisfy $U_σ ∩ U_τ = U_{σ ∩ τ}$ and cover, and $X_Δ$ is
separated and of finite type over the base ring.

## Main results

* `FourierMukai.Toric.isPullback_affineToricScheme`: $U_σ$ over an `R`-algebra `R'` is the base
  change of $U_σ$ over `R`.
* `FourierMukai.Toric.toricScheme.isPullback_baseChange`: $X_Δ$ over an `R`-algebra `R'` is the base
  change of $X_Δ$ over `R`.
* `FourierMukai.Toric.toricScheme.opensRange_ι_inf`: $U_σ ∩ U_τ = U_{σ ∩ τ}$.
* `FourierMukai.Toric.toricScheme.iSup_opensRange_ι`: the $U_σ$ cover $X_Δ$.
* `FourierMukai.Toric.toricScheme.isSeparated_toSpec`,
  `FourierMukai.Toric.toricScheme.locallyOfFiniteType_toSpec`,
  `FourierMukai.Toric.toricScheme.quasiCompact_toSpec`: $X_Δ$ is separated and of finite type.

## References

* [Lan26m] P. Lank, Reminder B.1.
* [Fred Rohrer, *The geometry of toric schemes*, arXiv:1207.0605v2]

## Tags

toric scheme, fan, separated, finite type
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraMonoidAlgebra TensorProduct

universe u v

namespace FourierMukai.Toric

variable {K : Type v} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (R : Type u) [CommRing R] {M : Type u} [AddCommGroup M]

/-- **Reminder B.1** (`remind:cd2-toric`), change of the ring: for a commutative `R`-algebra `R'`,
the scheme $\mathrm{Spec}\,R'[S_σ]$ is the base change of $\mathrm{Spec}\,R[S_σ]$ to
$\mathrm{Spec}\,R'$.

Source statement: "Then $U_\sigma \times_{\operatorname{Spec}(\mathbb{Z})}
\operatorname{Spec}(\Lambda) = \operatorname{Spec}(\Lambda[S_\sigma])$."

The source has $R = ℤ$. -/
@[paper Lan26m "remind:cd2-toric" "(base change)"]
theorem isPullback_affineToricScheme (R' : Type u) [CommRing R'] [Algebra R R']
    (σ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapRingHom (dualMonoid σ) (algebraMap R R'))))
      (Spec.map (CommRingCat.ofHom (algebraMap R' (AddMonoidAlgebra R' (dualMonoid σ)))))
      (Spec.map (CommRingCat.ofHom (algebraMap R (AddMonoidAlgebra R (dualMonoid σ)))))
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout R (AddMonoidAlgebra R (dualMonoid σ)) R'
      (AddMonoidAlgebra R' (dualMonoid σ)))

section BaseChange

variable (R' : Type u) [CommRing R'] [Algebra R R']
  {σ τ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)}

variable (σ) in
/-- The morphism $\mathrm{Spec}\,R'[S_σ] → \mathrm{Spec}\,R[S_σ]$ of a commutative `R`-algebra
`R'`. -/
noncomputable def affineBaseChange : affineToricScheme R' σ ⟶ affineToricScheme R σ :=
  Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapRingHom (dualMonoid σ) (algebraMap R R')))

@[reassoc]
theorem affineToricMap_affineBaseChange (h : τ ≤ σ) : affineToricMap R' h ≫
    affineBaseChange R R' σ = affineBaseChange R R' τ ≫ affineToricMap R h := by
  simp only [affineToricMap, affineBaseChange, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext x <;> simp

/-- The morphism $U_τ → U_σ$ over `R'` is the base change of the one over `R`. -/
theorem isPullback_affineToricMap_affineBaseChange (h : τ ≤ σ) :
    IsPullback (affineBaseChange R R' τ) (affineToricMap R' h) (affineToricMap R h)
      (affineBaseChange R R' σ) := by
  have key (Λ : Type u) [CommRing Λ] : affineToricMap Λ h ≫
      Spec.map (CommRingCat.ofHom (algebraMap Λ (AddMonoidAlgebra Λ (dualMonoid σ)))) =
        Spec.map (CommRingCat.ofHom (algebraMap Λ (AddMonoidAlgebra Λ (dualMonoid τ)))) := by
    rw [affineToricMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext x
    simp
  refine .of_bot ?_ (affineToricMap_affineBaseChange R R' h).symm
    (isPullback_affineToricScheme R R' σ)
  rw [key, key]
  exact isPullback_affineToricScheme R R' τ

end BaseChange

section Tensor

variable {ρ σ τ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)}

/-- The homomorphism $R[S_σ] ⊗_R R[S_τ] → R[S_{σ ∩ τ}]$. -/
private noncomputable def tensorAlgHom (h : ρ ≤ σ) (h' : ρ ≤ τ) :
    AddMonoidAlgebra R (dualMonoid σ) ⊗[R] AddMonoidAlgebra R (dualMonoid τ) →ₐ[R]
      AddMonoidAlgebra R (dualMonoid ρ) :=
  Algebra.TensorProduct.lift
    (AddMonoidAlgebra.mapDomainAlgHom R R (AddSubmonoid.inclusion (dualMonoid_anti h)))
    (AddMonoidAlgebra.mapDomainAlgHom R R (AddSubmonoid.inclusion (dualMonoid_anti h')))
    fun _ _ ↦ Commute.all _ _

private theorem SpecMap_tensorAlgHom_comp_includeLeft (h : ρ ≤ σ)
    (h' : ρ ≤ τ) : Spec.map (CommRingCat.ofHom (tensorAlgHom R h h').toRingHom) ≫
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) =
        affineToricMap R h := by
  rw [affineToricMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext x <;> simp [tensorAlgHom]

private theorem SpecMap_tensorAlgHom_comp_includeRight (h : ρ ≤ σ)
    (h' : ρ ≤ τ) : Spec.map (CommRingCat.ofHom (tensorAlgHom R h h').toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
        AddMonoidAlgebra R (dualMonoid τ) →ₐ[R] _).toRingHom) = affineToricMap R h' := by
  rw [affineToricMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext x <;> simp [tensorAlgHom]

end Tensor

namespace toricScheme

variable [Module.Free ℤ M] [Module.Finite ℤ M]
  (Δ : Set (PointedCone K (K ⊗[ℤ] Module.Dual ℤ M))) [IsFan Δ]

variable {Δ} in
@[reassoc (attr := simp)]
theorem affineToricMap_ι {σ τ : Δ} (h : τ.1 ≤ σ.1) :
    affineToricMap R h ≫ ι R Δ σ = ι R Δ τ :=
  colimit.w (affineToricFunctor R Δ) (homOfLE h)

variable {R Δ} in
@[simp]
theorem ι_affineToricMap_apply {σ τ : Δ} (h : τ.1 ≤ σ.1) (x : affineToricScheme R τ.1) :
    ι R Δ σ (affineToricMap R h x) = ι R Δ τ x := by
  rw [← Scheme.Hom.comp_apply, affineToricMap_ι]

variable {R Δ} in
/-- Two morphisms from a toric scheme that agree on the open subschemes $U_σ$ are equal. -/
@[ext]
theorem hom_ext {Y : Scheme.{u}} {f g : toricScheme R Δ ⟶ Y} (h : ∀ σ, ι R Δ σ ≫ f = ι R Δ σ ≫ g) :
    f = g :=
  colimit.hom_ext h

variable {R Δ} in
@[reassoc (attr := simp)]
theorem ι_desc {Y : Scheme.{u}} (f : ∀ σ : Δ, affineToricScheme R σ.1 ⟶ Y)
    (hf : ∀ (σ τ : Δ) (h : τ.1 ≤ σ.1), affineToricMap R h ≫ f σ = f τ) (σ : Δ) :
    ι R Δ σ ≫ desc f hf = f σ :=
  colimit.ι_desc _ _

@[reassoc (attr := simp)]
theorem ι_toSpec (σ : Δ) : ι R Δ σ ≫ toSpec R Δ =
    Spec.map (CommRingCat.ofHom (algebraMap R (AddMonoidAlgebra R (dualMonoid σ.1)))) :=
  ι_desc _ _ σ

variable {Δ} in
theorem opensRange_ι_mono {σ τ : Δ} (h : τ.1 ≤ σ.1) :
    (ι R Δ τ).opensRange ≤ (ι R Δ σ).opensRange := by
  rintro _ ⟨x, rfl⟩
  exact ⟨affineToricMap R h x, ι_affineToricMap_apply h x⟩

variable {Δ} in
/-- **Reminder B.1** (`remind:cd2-toric`), intersections: in the toric scheme of a fan,
$U_σ ∩ U_τ = U_{σ ∩ τ}$.

Source statement: "Moreover, every $U_\sigma$ is an open subscheme of $X_\Delta$, and $U_\sigma \cap
U_{\sigma^\prime} = U_{\sigma \cap \sigma^\prime}$ for all $\sigma, \sigma^\prime \in \Delta$."

That $U_σ$ is an open subscheme of $X_Δ$ is the instance
`FourierMukai.Toric.toricScheme.isOpenImmersion_ι`. -/
@[paper Lan26m "remind:cd2-toric" "(intersections)"]
theorem opensRange_ι_inf {σ τ ρ : Δ} (h : ρ.1 = σ.1 ⊓ τ.1) :
    (ι R Δ σ).opensRange ⊓ (ι R Δ τ).opensRange = (ι R Δ ρ).opensRange := by
  refine le_antisymm ?_ (le_inf (opensRange_ι_mono R (h.le.trans inf_le_left))
    (opensRange_ι_mono R (h.le.trans inf_le_right)))
  · rintro _ ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    obtain ⟨ν, f, g, z, rfl, rfl⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff _).1 hy
    have hν : ν.1 ≤ ρ.1 := h ▸ le_inf (leOfHom g) (leOfHom f)
    exact ⟨affineToricMap R hν z, (ι_affineToricMap_apply hν z).trans
      (ι_affineToricMap_apply (leOfHom g) z).symm⟩

/-- Every point of the toric scheme of a fan lies in some $U_σ$. -/
theorem exists_ι_eq (x : toricScheme R Δ) : ∃ (σ : Δ) (y : affineToricScheme R σ.1),
    ι R Δ σ y = x :=
  Scheme.IsLocallyDirected.ι_jointly_surjective (affineToricFunctor R Δ) x

/-- The open subschemes $U_σ$ cover the toric scheme of a fan. -/
theorem iSup_opensRange_ι : ⨆ σ, (ι R Δ σ).opensRange = ⊤ :=
  top_le_iff.1 fun x _ ↦ by
    obtain ⟨σ, y, rfl⟩ := exists_ι_eq R Δ x
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨σ, y, rfl⟩

/-- The open cover of the toric scheme of a fan by the schemes $U_σ$. -/
noncomputable def openCover : (toricScheme R Δ).OpenCover :=
  Scheme.IsLocallyDirected.openCover (affineToricFunctor R Δ)

variable {Δ} in
/-- The square of the open immersions of $U_{σ ∩ τ}$, $U_σ$, $U_τ$ and $X_Δ$ is cartesian. -/
theorem isPullback_affineToricMap_ι {σ τ ρ : Δ} (h : ρ.1 = σ.1 ⊓ τ.1) :
    IsPullback (affineToricMap R (h.le.trans inf_le_left))
      (affineToricMap R (h.le.trans inf_le_right))
      (ι R Δ σ) (ι R Δ τ) := by
  have h1 := h.le.trans inf_le_right
  have : IsOpenImmersion (affineToricMap R h1) :=
    isOpenImmersion_affineToricFunctor_map R Δ (homOfLE (Subtype.coe_le_coe.1 h1))
  refine IsOpenImmersion.isPullback _ _ _ _ (by simp) ((ι R Δ τ).image_injective ?_)
  dsimp only
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_comm, opensRange_ι_inf R h,
    ← Scheme.Hom.opensRange_comp]
  simp only [affineToricMap_ι]

section BaseChange

variable (R' : Type u) [CommRing R'] [Algebra R R']

/-- The morphism from the toric scheme over an `R`-algebra `R'` to the toric scheme over `R`, given
on $U_σ$ by the homomorphism $R[S_σ] → R'[S_σ]$. -/
noncomputable def baseChange : toricScheme R' Δ ⟶ toricScheme R Δ :=
  desc (fun σ ↦ affineBaseChange R R' σ.1 ≫ ι R Δ σ) fun σ τ h ↦ by
    rw [affineToricMap_affineBaseChange_assoc, affineToricMap_ι]

@[reassoc (attr := simp)]
theorem ι_baseChange (σ : Δ) :
    ι R' Δ σ ≫ baseChange R Δ R' = affineBaseChange R R' σ.1 ≫ ι R Δ σ :=
  ι_desc _ _ σ

/-- The open subscheme $U_σ$ of the toric scheme over `R'` is the preimage of the open subscheme
$U_σ$ of the toric scheme over `R`. -/
theorem isPullback_affineBaseChange_ι (σ : Δ) :
    IsPullback (affineBaseChange R R' σ.1) (ι R' Δ σ) (ι R Δ σ) (baseChange R Δ R') := by
  refine IsOpenImmersion.isPullback _ _ _ _ (ι_baseChange R Δ R' σ) (le_antisymm (fun x hx ↦ ?_) ?_)
  · obtain ⟨τ, y, rfl⟩ := exists_ι_eq R' Δ x
    let ρ : Δ := ⟨τ.1 ⊓ σ.1, IsFan.inf_mem τ.2 σ.2⟩
    have hρ : ρ.1 ≤ τ.1 := inf_le_left
    have h1 : ι R Δ τ (affineBaseChange R R' τ.1 y) ∈ (ι R Δ ρ).opensRange := by
      rw [← opensRange_ι_inf R (σ := τ) (τ := σ) rfl, ← Scheme.Hom.comp_apply, ← ι_baseChange,
        Scheme.Hom.comp_apply]
      refine ⟨⟨affineBaseChange R R' τ.1 y, ?_⟩, hx⟩
      rw [← Scheme.Hom.comp_apply, ← ι_baseChange, Scheme.Hom.comp_apply]
    obtain ⟨z, hz⟩ := h1
    have h2 : affineToricMap R hρ z = affineBaseChange R R' τ.1 y :=
      (ι R Δ τ).isOpenEmbedding.injective ((ι_affineToricMap_apply hρ z).trans hz)
    obtain ⟨w, -, rfl⟩ := Scheme.exists_preimage_of_isPullback
      (isPullback_affineToricMap_affineBaseChange R R' hρ) z y h2
    exact ⟨affineToricMap R' inf_le_right w, (ι_affineToricMap_apply (τ := ρ) inf_le_right w).trans
      (ι_affineToricMap_apply hρ w).symm⟩
  · rintro _ ⟨y, rfl⟩
    refine ⟨affineBaseChange R R' σ.1 y, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← ι_baseChange, Scheme.Hom.comp_apply]

/-- **Reminder B.1** (`remind:cd2-toric`), change of the ring: for a commutative `R`-algebra `R'`,
the toric scheme of a fan over `R'` is the base change of the toric scheme over `R`.  The source has
this for the open subschemes $U_σ$ (`isPullback_affineToricScheme`). -/
theorem isPullback_baseChange :
    IsPullback (baseChange R Δ R') (toSpec R' Δ) (toSpec R Δ)
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))) := by
  refine Scheme.isPullback_of_openCover _ _ _ _ (openCover R Δ) fun σ ↦ ?_
  change IsPullback (pullback.snd (baseChange R Δ R') (ι R Δ (id (α := Δ) σ)))
    (pullback.fst (baseChange R Δ R') (ι R Δ (id (α := Δ) σ)) ≫ toSpec R' Δ)
    (ι R Δ (id (α := Δ) σ) ≫ toSpec R Δ) _
  generalize id (α := Δ) σ = σ
  let e := (isPullback_affineBaseChange_ι R Δ R' σ).flip.isoPullback
  refine .of_iso (isPullback_affineToricScheme R R' σ.1) e (.refl _) (.refl _) (.refl _) ?_ ?_ ?_ ?_
  · simp [e, affineBaseChange]
  · simp [e]
  · simp
  · simp

end BaseChange

variable {Δ} in
/-- The ring of $U_{σ ∩ τ}$ is generated by the images of the rings of $U_σ$ and $U_τ$, because
$S_{σ ∩ τ} = S_σ + S_τ$. -/
private theorem surjective_tensorAlgHom {σ τ ρ : Δ} (h : ρ.1 = σ.1 ⊓ τ.1) :
    Function.Surjective (tensorAlgHom R (h.le.trans inf_le_left) (h.le.trans inf_le_right)) := by
  rw [← AlgHom.range_eq_top, ← top_le_iff]
  intro x _
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  | single n r =>
    obtain ⟨n, hn⟩ := n
    obtain ⟨a, ha, b, hb, rfl⟩ := AddSubmonoid.mem_sup.1 (((h ▸
      (IsFan.isRationalCone σ.1 σ.2).dualMonoid_inf (IsFan.isRationalCone τ.1 τ.2)
        (IsFan.isFaceOf_inf σ.1 σ.2 τ.1 τ.2)
        (inf_comm τ.1 σ.1 ▸ IsFan.isFaceOf_inf τ.1 τ.2 σ.1 σ.2) :
      dualMonoid ρ.1 = dualMonoid σ.1 ⊔ dualMonoid τ.1).le) hn)
    refine ⟨.single ⟨a, ha⟩ r ⊗ₜ .single ⟨b, hb⟩ 1, ?_⟩
    simp only [tensorAlgHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.lift_tmul,
      AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single,
      AddMonoidAlgebra.single_mul_single, mul_one]
    rfl

variable {Δ} in
/-- The morphism from $U_{σ ∩ τ} = U_σ ∩ U_τ$ to the product of $U_σ$ and $U_τ$ over
$\mathrm{Spec}\,R$ is a closed immersion. -/
private theorem isClosedImmersion_mapDesc_ι {σ τ ρ : Δ} (h : ρ.1 = σ.1 ⊓ τ.1) :
    IsClosedImmersion (pullback.mapDesc (ι R Δ σ) (ι R Δ τ) (toSpec R Δ)) := by
  let A := AddMonoidAlgebra R (dualMonoid σ.1)
  let B := AddMonoidAlgebra R (dualMonoid τ.1)
  let e := pullback.congrHom (ι_toSpec R Δ σ) (ι_toSpec R Δ τ) ≪≫ pullbackSpecIso R A B
  let i := (isPullback_affineToricMap_ι R h).isoPullback
  have key : i.hom ≫ pullback.mapDesc (ι R Δ σ) (ι R Δ τ) (toSpec R Δ) ≫ e.hom =
      Spec.map (CommRingCat.ofHom
        (tensorAlgHom R (h.le.trans inf_le_left) (h.le.trans inf_le_right)).toRingHom) := by
    rw [← Category.assoc, ← Iso.eq_comp_inv]
    apply pullback.hom_ext
    · simpa [e, i] using (SpecMap_tensorAlgHom_comp_includeLeft R _ _).symm
    · simpa [e, i] using (SpecMap_tensorAlgHom_comp_includeRight R _ _).symm
  rw [← MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _ e.hom,
    ← MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) i.hom, key]
  exact IsClosedImmersion.spec_of_surjective _ (surjective_tensorAlgHom R h)

/-- **Reminder B.1** (`remind:cd2-toric`), separatedness: the toric scheme of a fan is separated.

Source statement: "It is separated and of finite type over $\mathbb{Z}$." -/
@[paper Lan26m "remind:cd2-toric" "(separated)"]
instance isSeparated_toSpec : IsSeparated (toSpec R Δ) :=
  .of_isClosedImmersion_mapDesc _ (openCover R Δ) fun σ τ ↦ by
    exact isClosedImmersion_mapDesc_ι R (σ := σ) (τ := τ) (ρ := ⟨_, IsFan.inf_mem σ.2 τ.2⟩) rfl

/-- **Reminder B.1** (`remind:cd2-toric`), finiteness: the toric scheme of a fan is locally of
finite type over the base ring; it is quasi-compact by `quasiCompact_toSpec`. -/
@[paper Lan26m "remind:cd2-toric" "(finite type)"]
instance locallyOfFiniteType_toSpec : LocallyOfFiniteType (toSpec R Δ) := by
  have (σ : (openCover R Δ).I₀) : IsAffine ((openCover R Δ).X σ) :=
    inferInstanceAs (IsAffine (affineToricScheme R (Subtype.val (p := (· ∈ Δ)) σ)))
  refine (HasRingHomProperty.iff_of_source_openCover (P := @LocallyOfFiniteType)
    (openCover R Δ)).2 fun σ ↦ (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).1 ?_
  change LocallyOfFiniteType (ι R Δ (id (α := Δ) σ) ≫ toSpec R Δ)
  generalize id (α := Δ) σ = σ
  rw [ι_toSpec, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  have : AddMonoid.FG (dualMonoid σ.1) := (AddMonoid.fg_iff_addSubmonoid_fg _).2
    (IsFan.isRationalCone σ.1 σ.2).fg_dualMonoid
  exact RingHom.finiteType_algebraMap.2 inferInstance

/-- The toric scheme of a fan is quasi-compact. -/
instance compactSpace : CompactSpace (toricScheme R Δ) := by
  have := (IsFan.finite (Δ := Δ)).to_subtype
  refine ⟨?_⟩
  have h : (⋃ σ, Set.range (ι R Δ σ) : Set (toricScheme R Δ)) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 (exists_ι_eq R Δ x)
  rw [← h]
  exact isCompact_iUnion fun σ ↦ isCompact_range (ι R Δ σ).continuous

instance quasiCompact_toSpec : QuasiCompact (toSpec R Δ) :=
  (quasiCompact_iff_compactSpace _).2 inferInstance

end toricScheme

end FourierMukai.Toric
