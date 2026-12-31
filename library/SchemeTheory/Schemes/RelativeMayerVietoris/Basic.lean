/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeMayerVietoris/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.Schemes.RelativeMayerVietoris.Restriction

/-!
# Relative Mayer–Vietoris in degree zero

Let `F` be a module on a scheme and let `Φ_W = j_{W,*} j_W^* F` for an open `W`. For opens `U` and
`V` the module `Φ_{U ⊔ V}` is the kernel of the difference of the restrictions `Φ_U ⊞ Φ_V ⟶ Φ_{U ⊓
V}`. On sections this is the sheaf condition.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeMayerVietoris.mvDiff`: the difference of the restrictions.
* `DCAG.AlgebraicGeometry.RelativeMayerVietoris.mvRes`: the pair of restrictions `Φ_{U ⊔ V} ⟶ Φ_U ⊞
  Φ_V`.
* `DCAG.AlgebraicGeometry.RelativeMayerVietoris.mayerVietorisIso`: the isomorphism `Φ_{U ⊔ V} ≅ ker
  (mvDiff)`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeMayerVietoris.mayerVietorisIso_hom_comp_ι`: followed by the
  inclusion of the kernel, the isomorphism is `mvRes`.

## References

* [Stacks Project, Tag 01LC](https://stacks.math.columbia.edu/tag/01LC)
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace DCAG.AlgebraicGeometry.RelativeMayerVietoris

variable {X : Scheme.{u}}

/-! ### The two remaining inequalities of opens -/

/-- The open `(U ⊔ V) ⊓ T` is covered by `U ⊓ T` and `V ⊓ T`, in the spelling in which these are
the opens over which the Mayer–Vietoris modules have their sections. -/
theorem sup_image_preimage_le (U V T : X.Opens) :
    (U ⊔ V).ι ''ᵁ ((U ⊔ V).ι ⁻¹ᵁ T) ≤ U.ι ''ᵁ (U.ι ⁻¹ᵁ T) ⊔ V.ι ''ᵁ (V.ι ⁻¹ᵁ T) := by
  rw [ι_image_preimage, ι_image_preimage, ι_image_preimage, inf_sup_right]

/-- The intersection of `U ⊓ T` and `V ⊓ T` is contained in `(U ⊓ V) ⊓ T`, in the same
spelling. -/
theorem inf_image_preimage_le (U V T : X.Opens) :
    U.ι ''ᵁ (U.ι ⁻¹ᵁ T) ⊓ V.ι ''ᵁ (V.ι ⁻¹ᵁ T) ≤ (U ⊓ V).ι ''ᵁ ((U ⊓ V).ι ⁻¹ᵁ T) := by
  rw [ι_image_preimage, ι_image_preimage, ι_image_preimage]
  exact fun x hx ↦ ⟨⟨hx.1.1, hx.2.1⟩, hx.1.2⟩

/-! ### Elementary facts about sections of morphisms -/

/-- Applying a composite to a section is applying the factors in turn. -/
theorem app_comp_apply {M N K : X.Modules} (φ : M ⟶ N) (ψ : N ⟶ K) (T : X.Opens) (x : Γ(M, T)) :
    ψ.app T (φ.app T x) = (φ ≫ ψ).app T x :=
  rfl

/-- The negative of a morphism of `𝒪_X`-modules on sections. -/
theorem neg_app {M N : X.Modules} (φ : M ⟶ N) (T : X.Opens) : (-φ).app T = -φ.app T := by
  rw [← zero_sub, Scheme.Modules.Hom.sub_app, Scheme.Modules.Hom.zero_app, zero_sub]

/-- **`biprod.total` on sections.** A section of `M ⊞ N` over `T` is the sum of the images of its
two components. -/
theorem biprod_app_total {M N : X.Modules} (T : X.Opens) (z : Γ(M ⊞ N, T)) :
    (biprod.inl : M ⟶ M ⊞ N).app T ((biprod.fst : M ⊞ N ⟶ M).app T z)
      + (biprod.inr : N ⟶ M ⊞ N).app T ((biprod.snd : M ⊞ N ⟶ N).app T z) = z := by
  have e : ((biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr : M ⊞ N ⟶ M ⊞ N)).app T z
      = Scheme.Modules.Hom.app (𝟙 (M ⊞ N)) T z :=
    congr($(biprod.total (X := M) (Y := N)).app T z)
  rw [Scheme.Modules.Hom.add_app, AddCommGrpCat.hom_add_apply, Scheme.Modules.Hom.id_app,
    ConcreteCategory.id_apply] at e
  rw [app_comp_apply, app_comp_apply]
  exact e

/-- The two projections of a biproduct are jointly injective on sections. -/
theorem biprod_app_ext {M N : X.Modules} (T : X.Opens) {z w : Γ(M ⊞ N, T)}
    (h₁ : (biprod.fst : M ⊞ N ⟶ M).app T z = (biprod.fst : M ⊞ N ⟶ M).app T w)
    (h₂ : (biprod.snd : M ⊞ N ⟶ N).app T z = (biprod.snd : M ⊞ N ⟶ N).app T w) : z = w := by
  rw [← biprod_app_total T z, ← biprod_app_total T w, h₁, h₂]

/-! ### The Mayer–Vietoris maps -/

variable (F : X.Modules) (U V : X.Opens)

/-- The first projection of `Φ_U ⊞ Φ_V`, with its type fixed. -/
noncomputable abbrev mvFst : pushRestrict F U ⊞ pushRestrict F V ⟶ pushRestrict F U := biprod.fst

/-- The second projection of `Φ_U ⊞ Φ_V`, with its type fixed. -/
noncomputable abbrev mvSnd : pushRestrict F U ⊞ pushRestrict F V ⟶ pushRestrict F V := biprod.snd

/-- The first inclusion into `Φ_U ⊞ Φ_V`, with its type fixed. -/
noncomputable abbrev mvInl : pushRestrict F U ⟶ pushRestrict F U ⊞ pushRestrict F V := biprod.inl

/-- The second inclusion into `Φ_U ⊞ Φ_V`, with its type fixed. -/
noncomputable abbrev mvInr : pushRestrict F V ⟶ pushRestrict F U ⊞ pushRestrict F V := biprod.inr

/-- **The difference of the two restrictions** `Φ_U ⊞ Φ_V ⟶ Φ_{U ⊓ V}`. Its kernel is the
degree-`0` relative Mayer–Vietoris object. -/
noncomputable def mvDiff : pushRestrict F U ⊞ pushRestrict F V ⟶ pushRestrict F (U ⊓ V) :=
  biprod.desc (resPush F inf_le_left) (-resPush F inf_le_right)

/-- **The pair of restrictions** `Φ_{U ⊔ V} ⟶ Φ_U ⊞ Φ_V`. -/
noncomputable def mvRes : pushRestrict F (U ⊔ V) ⟶ pushRestrict F U ⊞ pushRestrict F V :=
  biprod.lift (resPush F le_sup_left) (resPush F le_sup_right)

/-- The two restrictions of a section of `Φ_{U ⊔ V}` agree on `U ⊓ V`: the Mayer–Vietoris square
commutes. -/
theorem mvRes_comp_mvDiff : mvRes F U V ≫ mvDiff F U V = 0 := by
  rw [mvRes, mvDiff, biprod.lift_desc, Preadditive.comp_neg, resPush_comp, resPush_comp,
    add_neg_cancel]

/-- The first component of `mvRes` is the restriction `Φ_{U ⊔ V} ⟶ Φ_U`. -/
@[simp] theorem mvRes_comp_fst : mvRes F U V ≫ mvFst F U V = resPush F le_sup_left :=
  biprod.lift_fst _ _

/-- The second component of `mvRes` is the restriction `Φ_{U ⊔ V} ⟶ Φ_V`. -/
@[simp] theorem mvRes_comp_snd : mvRes F U V ≫ mvSnd F U V = resPush F le_sup_right :=
  biprod.lift_snd _ _

/-- `mvDiff` restricted to `Φ_U` is the restriction `Φ_U ⟶ Φ_{U ⊓ V}`. -/
@[simp] theorem inl_comp_mvDiff : mvInl F U V ≫ mvDiff F U V = resPush F inf_le_left :=
  biprod.inl_desc _ _

/-- `mvDiff` restricted to `Φ_V` is minus the restriction `Φ_V ⟶ Φ_{U ⊓ V}`. -/
@[simp] theorem inr_comp_mvDiff : mvInr F U V ≫ mvDiff F U V = -resPush F inf_le_right :=
  biprod.inr_desc _ _

/-! ### The sheaf condition on sections -/

/-- The first component of `mvRes` on sections is the restriction to `U ⊓ T`. -/
theorem mvRes_app_fst (T : X.Opens) (x : Γ(pushRestrict F (U ⊔ V), T)) :
    (mvFst F U V).app T ((mvRes F U V).app T x) =
      res F (image_preimage_mono le_sup_left T) x := by
  have h : (mvRes F U V ≫ mvFst F U V).app T = res F (image_preimage_mono le_sup_left T) := by
    rw [mvRes_comp_fst, resPush_app]
  exact (app_comp_apply _ _ T x).trans (congr($h x))

/-- The second component of `mvRes` on sections is the restriction to `V ⊓ T`. -/
theorem mvRes_app_snd (T : X.Opens) (x : Γ(pushRestrict F (U ⊔ V), T)) :
    (mvSnd F U V).app T ((mvRes F U V).app T x) =
      res F (image_preimage_mono le_sup_right T) x := by
  have h : (mvRes F U V ≫ mvSnd F U V).app T = res F (image_preimage_mono le_sup_right T) := by
    rw [mvRes_comp_snd, resPush_app]
  exact (app_comp_apply _ _ T x).trans (congr($h x))

/-- **Separatedness.** `mvRes` is injective on sections: a section of `Φ_{U ⊔ V}` is determined by
its restrictions to `U` and `V`. -/
theorem injective_mvRes_app (T : X.Opens) : Function.Injective ((mvRes F U V).app T) :=
  fun x y hxy ↦ eq_of_res_eq₂ F (sup_image_preimage_le U V T)
    (image_preimage_mono le_sup_left T) (image_preimage_mono le_sup_right T) x y
    (((mvRes_app_fst F U V T x).symm.trans
      (congrArg (fun z ↦ (mvFst F U V).app T z) hxy)).trans (mvRes_app_fst F U V T y))
    (((mvRes_app_snd F U V T x).symm.trans
      (congrArg (fun z ↦ (mvSnd F U V).app T z) hxy)).trans (mvRes_app_snd F U V T y))

/-- `mvDiff` on the image of the first inclusion is the restriction to `U ⊓ V`. -/
theorem mvDiff_app_inl (T : X.Opens) (x : Γ(pushRestrict F U, T)) :
    (mvDiff F U V).app T ((mvInl F U V).app T x) =
      res F (image_preimage_mono inf_le_left T) x := by
  have h : (mvInl F U V ≫ mvDiff F U V).app T = res F (image_preimage_mono inf_le_left T) := by
    rw [inl_comp_mvDiff, resPush_app]
  exact (app_comp_apply _ _ T x).trans (congr($h x))

/-- `mvDiff` on the image of the second inclusion is minus the restriction to `U ⊓ V`. -/
theorem mvDiff_app_inr (T : X.Opens) (x : Γ(pushRestrict F V, T)) :
    (mvDiff F U V).app T ((mvInr F U V).app T x) =
      -res F (image_preimage_mono inf_le_right T) x := by
  have h : (mvInr F U V ≫ mvDiff F U V).app T =
      -res F (image_preimage_mono inf_le_right T) := by
    rw [inr_comp_mvDiff, neg_app]
    exact congrArg Neg.neg (resPush_app F inf_le_right T)
  exact (app_comp_apply _ _ T x).trans (congr($h x))

/-- **Gluing.** A section of `Φ_U ⊞ Φ_V` killed by the difference of the restrictions comes from a
section of `Φ_{U ⊔ V}`. -/
theorem exists_mvRes_app (T : X.Opens) (b : Γ(pushRestrict F U ⊞ pushRestrict F V, T))
    (hb : (mvDiff F U V).app T b = 0) : ∃ a, (mvRes F U V).app T a = b := by
  have hsum : (mvDiff F U V).app T ((mvInl F U V).app T ((mvFst F U V).app T b))
      + (mvDiff F U V).app T ((mvInr F U V).app T ((mvSnd F U V).app T b)) = 0 := by
    rw [← map_add, biprod_app_total T b, hb]
  rw [mvDiff_app_inl, mvDiff_app_inr] at hsum
  obtain ⟨a, ha₁, ha₂⟩ := exists_gluing₂ F (sup_image_preimage_le U V T)
    (image_preimage_mono le_sup_left T) (image_preimage_mono le_sup_right T)
    (image_preimage_mono inf_le_left T) (image_preimage_mono inf_le_right T)
    (inf_image_preimage_le U V T) ((mvFst F U V).app T b) ((mvSnd F U V).app T b)
    (add_neg_eq_zero.mp hsum)
  exact ⟨a, biprod_app_ext T ((mvRes_app_fst F U V T a).trans ha₁)
    ((mvRes_app_snd F U V T a).trans ha₂)⟩

/-! ### The isomorphism -/

/-- The canonical map from `Φ_{U ⊔ V}` to the kernel of the difference of the restrictions. -/
noncomputable def mvKernelLift : pushRestrict F (U ⊔ V) ⟶ kernel (mvDiff F U V) :=
  kernel.lift _ (mvRes F U V) (mvRes_comp_mvDiff F U V)

/-- The canonical map into the kernel, followed by the kernel inclusion, is `mvRes`. -/
@[reassoc (attr := simp)]
theorem mvKernelLift_comp_ι : mvKernelLift F U V ≫ kernel.ι _ = mvRes F U V :=
  kernel.lift_ι _ _ _

/-- The canonical map from `Φ_{U ⊔ V}` to the kernel is an isomorphism. -/
instance isIso_mvKernelLift : IsIso (mvKernelLift F U V) := by
  rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
  intro T
  rw [ConcreteCategory.isIso_iff_bijective]
  have hfac : ∀ x, (kernel.ι (mvDiff F U V)).app T ((mvKernelLift F U V).app T x)
      = (mvRes F U V).app T x := fun x ↦
    (app_comp_apply _ _ T x).trans (congr($(mvKernelLift_comp_ι F U V).app T x))
  have hinj : Function.Injective ((kernel.ι (mvDiff F U V)).app T) :=
    injective_app_of_mono _ T
  refine ⟨fun x y hxy ↦ injective_mvRes_app F U V T ?_, fun y ↦ ?_⟩
  · rw [← hfac x, ← hfac y, hxy]
  · have h0 : (mvDiff F U V).app T ((kernel.ι (mvDiff F U V)).app T y) = 0 := by
      rw [app_comp_apply, kernel.condition, Scheme.Modules.Hom.zero_app]
      exact AddCommGrpCat.zero_apply _ _ y
    obtain ⟨a, ha⟩ := exists_mvRes_app F U V T _ h0
    exact ⟨a, hinj ((hfac a).trans ha)⟩

/-- **Relative Mayer–Vietoris in degree zero.** The module `Φ_{U ⊔ V}` is the kernel of the
difference of the restrictions `Φ_U ⊞ Φ_V ⟶ Φ_{U ⊓ V}`. -/
noncomputable def mayerVietorisIso :
    pushRestrict F (U ⊔ V) ≅ kernel (mvDiff F U V) :=
  asIso (mvKernelLift F U V)

/-- The forward map of `mayerVietorisIso` is `mvKernelLift`. -/
@[simp] theorem mayerVietorisIso_hom : (mayerVietorisIso F U V).hom = mvKernelLift F U V := rfl

/-- The Mayer–Vietoris isomorphism is the pair of restrictions. -/
@[reassoc (attr := simp)]
theorem mayerVietorisIso_hom_comp_ι :
    (mayerVietorisIso F U V).hom ≫ kernel.ι _ = mvRes F U V :=
  mvKernelLift_comp_ι F U V

end DCAG.AlgebraicGeometry.RelativeMayerVietoris
