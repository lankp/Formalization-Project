/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/Jacobian/RigidifiedPicardFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.RigidifiedPicardGluing
public import SchemeTheory.PicardSchemesOfCurves.SmallGroup

/-!
# The rigidified Picard functor

Let $f \colon X \to S$ be a morphism of schemes with a section $\sigma$. For an $S$-scheme $T$ let
$\sigma_T \colon T \to X_T = X \times_S T$ be the induced section. The *rigidified Picard functor*
$\operatorname{Pic}_{X/S,\sigma}$ sends $T$ to the group of the Picard classes of $X_T$ whose
pullback along $\sigma_T$ is trivial. It is a Zariski sheaf on the category of $S$-schemes if
$\mathcal{O}_T \to \pi_* \mathcal{O}_{X_T}$ is an isomorphism for all $T$, where
$\pi \colon X_T \to T$ is the projection.

## Main definitions

* `DCAG.RigidifiedPicard.group`: the subgroup $\operatorname{Pic}_{X/S,\sigma}(T)$ of
  $\operatorname{Pic}(X_T)$.
* `DCAG.RigidifiedPicard.functor`: the rigidified Picard functor.
* `DCAG.RigidifiedPicard.subfunctor`: the subfunctor given by subgroups that are stable under base
  change.

## Main results

* `DCAG.RigidifiedPicard.isSheaf_functor`: the rigidified Picard functor is a Zariski sheaf.
* `DCAG.RigidifiedPicard.isSheaf_subfunctor`: so is the subfunctor given by a local condition.

## References

* [Stacks Project, Tag 0B9N](https://stacks.math.columbia.edu/tag/0B9N)
* [Stacks Project, Tag 0B9V](https://stacks.math.columbia.edu/tag/0B9V)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace DCAG.RigidifiedPicard

variable {X S : Scheme.{u}} (f : X ⟶ S) (σ : S ⟶ X) (hσ : σ ≫ f = 𝟙 S)

/-- The isomorphism from the small Picard group of a scheme to its Picard group. It is an
abbreviation, so that the results on `smallPicardGroupAddEquiv` apply. -/
abbrev smallEquiv (Y : Scheme.{u}) : DCAG.Picard.smallOfScheme Y ≃+ DCAG.Picard.ofScheme Y :=
  DCAG.Picard.smallPicardGroupAddEquiv Y.presheaf (DCAG.RingedSpace.structureIsSheaf _)

/-- The isomorphism `smallEquiv` commutes with the pullback of Picard classes. -/
@[simp]
theorem smallEquiv_smallSchemePullbackClassHom {Y Z : Scheme.{u}} (g : Y ⟶ Z)
    (x : DCAG.Picard.smallOfScheme Z) :
    smallEquiv Y (DCAG.Picard.smallSchemePullbackClassHom g x) =
      DCAG.Picard.schemePullbackClass g (smallEquiv Z x) :=
  DCAG.Picard.smallPicardGroupAddEquiv_smallPullbackClassHom _ _

/-- The group `Pic_{X/S,σ}(T)` of the Picard classes of `X_T` whose pullback along the section `σ_T`
is trivial. -/
def group (T : Over S) : AddSubgroup (DCAG.Picard.smallOfScheme (bc f T)) :=
  (DCAG.Picard.smallSchemePullbackClassHom (bcSection f σ hσ T)).ker

/-- A class lies in `Pic_{X/S,σ}(T)` if and only if its pullback along `σ_T` is trivial in the
Picard group. -/
theorem mem_group_iff (T : Over S) (x : DCAG.Picard.smallOfScheme (bc f T)) :
    x ∈ group f σ hσ T ↔
      DCAG.Picard.schemePullbackClass (bcSection f σ hσ T) (smallEquiv _ x) = 0 := by
  rw [group, AddMonoidHom.mem_ker, ← smallEquiv_smallSchemePullbackClassHom,
    AddEquiv.map_eq_zero_iff]

/-- Pullback along `X_T ⟶ X_U` sends `Pic_{X/S,σ}(U)` into `Pic_{X/S,σ}(T)`. -/
theorem smallSchemePullbackClassHom_bcMap_mem {T U : Over S} (g : T ⟶ U)
    (x : DCAG.Picard.smallOfScheme (bc f U)) (hx : x ∈ group f σ hσ U) :
    DCAG.Picard.smallSchemePullbackClassHom (bcMap f g) x ∈ group f σ hσ T := by
  rw [group, AddMonoidHom.mem_ker, DCAG.Picard.smallSchemePullbackClassHom_comp,
    bcSection_comp_bcMap, ← DCAG.Picard.smallSchemePullbackClassHom_comp]
  rw [group, AddMonoidHom.mem_ker] at hx
  rw [hx, map_zero]

/-- The pullback `Pic_{X/S,σ}(U) → Pic_{X/S,σ}(T)` along `X_T ⟶ X_U`. -/
def groupMap {T U : Over S} (g : T ⟶ U) : group f σ hσ U →+ group f σ hσ T :=
  ((DCAG.Picard.smallSchemePullbackClassHom (bcMap f g)).comp
    (group f σ hσ U).subtype).codRestrict _ fun x ↦
      smallSchemePullbackClassHom_bcMap_mem f σ hσ g x.1 x.2

/-- The Picard class of `groupMap f σ hσ g x` is the pullback of `x` along `X_T ⟶ X_U`. -/
@[simp]
theorem coe_groupMap {T U : Over S} (g : T ⟶ U) (x : group f σ hσ U) :
    (groupMap f σ hσ g x : DCAG.Picard.smallOfScheme (bc f T)) =
      DCAG.Picard.smallSchemePullbackClassHom (bcMap f g) x :=
  rfl

/-- The pullback along the identity of `T` is the identity of `Pic_{X/S,σ}(T)`. -/
theorem groupMap_id (T : Over S) (x : group f σ hσ T) : groupMap f σ hσ (𝟙 T) x = x := by
  ext
  rw [coe_groupMap, bcMap_id, DCAG.Picard.smallSchemePullbackClassHom_id]

/-- The pullback along a composite is the composite of the pullbacks. -/
theorem groupMap_comp {T U V : Over S} (g : T ⟶ U) (h : U ⟶ V) (x : group f σ hσ V) :
    groupMap f σ hσ (g ≫ h) x = groupMap f σ hσ g (groupMap f σ hσ h x) := by
  ext
  rw [coe_groupMap, coe_groupMap, coe_groupMap, bcMap_comp,
    DCAG.Picard.smallSchemePullbackClassHom_comp]

/-- The *rigidified Picard functor* `Pic_{X/S,σ}` on the category of `S`-schemes, with values in
groups. -/
def functor : (Over S)ᵒᵖ ⥤ GrpCat.{u} where
  obj T := GrpCat.of (Multiplicative (group f σ hσ T.unop))
  map g := GrpCat.ofHom (AddMonoidHom.toMultiplicative (groupMap f σ hσ g.unop))
  map_id T := by
    refine GrpCat.hom_ext (MonoidHom.ext fun x ↦ ?_)
    exact congrArg Multiplicative.ofAdd (groupMap_id f σ hσ T.unop (Multiplicative.toAdd x))
  map_comp g h := by
    refine GrpCat.hom_ext (MonoidHom.ext fun x ↦ ?_)
    exact congrArg Multiplicative.ofAdd
      (groupMap_comp f σ hσ h.unop g.unop (Multiplicative.toAdd x))

/-! ### The Zariski sheaf property -/

/-- The base change of a Zariski covering family of `S`-schemes is an fpqc covering of `X_T`. -/
theorem bc_mem_fpqc_of_zariski {T : Over S} {ι : Type*} {U : ι → Over S} (g : ∀ i, U i ⟶ T)
    (hg : Presieve.ofArrows (fun i ↦ (U i).left) (fun i ↦ (g i).left) ∈
      Scheme.precoverage @IsOpenImmersion T.left) :
    Presieve.ofArrows (fun i ↦ bc f (U i)) (fun i ↦ bcMap f (g i)) ∈
      Scheme.fpqcPrecoverage.{u} (bc f T) :=
  Scheme.zariskiPrecoverage_le_fpqcPrecoverage _ (bc_mem_of_mem f _ g hg)

include hσ in
/-- Every Picard class `c` of `X_T` differs from one that is trivial along the section by the
pullback of a class of `T`. If `c` is trivial along the section on `X_U` for some `U ⟶ T`, the
difference is trivial on `X_U`. -/
private theorem exists_section_eq_zero {T : Over S} (c : DCAG.Picard.ofScheme (bc f T)) :
    ∃ c₀ : DCAG.Picard.ofScheme (bc f T),
      DCAG.Picard.schemePullbackClass (bcSection f σ hσ T) c₀ = 0 ∧ ∀ (U : Over S) (g : U ⟶ T),
        DCAG.Picard.schemePullbackClass (bcSection f σ hσ U)
          (DCAG.Picard.schemePullbackClass (bcMap f g) c) = 0 →
        DCAG.Picard.schemePullbackClass (bcMap f g) c₀ =
          DCAG.Picard.schemePullbackClass (bcMap f g) c := by
  refine ⟨c - DCAG.Picard.schemePullbackClass (bcProj f T)
    (DCAG.Picard.schemePullbackClass (bcSection f σ hσ T) c), ?_, fun U g h ↦ ?_⟩
  · exact (map_sub (DCAG.Picard.schemePullbackClassHom (bcSection f σ hσ T)) _ _).trans
      (sub_eq_zero.2 (schemePullbackClass_bcSection_bcProj f σ hσ T _).symm)
  · refine (map_sub (DCAG.Picard.schemePullbackClassHom (bcMap f g)) _ _).trans
      (sub_eq_self.2 ?_)
    refine (schemePullbackClass_bcProj_natural f g _).trans ?_
    rw [← schemePullbackClass_bcSection_natural, h]
    exact map_zero (DCAG.Picard.schemePullbackClassHom _)

/-- **Gluing in `Pic_{X/S,σ}`**: elements on the members of a Zariski covering family of `T` that
agree over common refinements are the restrictions of exactly one element of `Pic_{X/S,σ}(T)`. -/
theorem existsUnique_group_glue (hOiso : ∀ U : Over S, IsIso (bcProj f U).toLRSHom.toHom.c)
    {T : Over S} {ι : Type (u + 1)} {U : ι → Over S} (g : ∀ i, U i ⟶ T)
    (hR : Presieve.ofArrows (fun i ↦ (U i).left) (fun i ↦ (g i).left) ∈
      Scheme.precoverage @IsOpenImmersion T.left)
    (x : ∀ i, group f σ hσ (U i))
    (hx : ∀ (V : Over S) (i j : ι) (a : V ⟶ U i) (b : V ⟶ U j), a ≫ g i = b ≫ g j →
      groupMap f σ hσ a (x i) = groupMap f σ hσ b (x j)) :
    ∃! t : group f σ hσ T, ∀ i, groupMap f σ hσ (g i) t = x i := by
  have hcov := bc_mem_fpqc_of_zariski f g hR
  have hx₀ i := (mem_group_iff f σ hσ (U i) _).1 (x i).2
  obtain ⟨c, hc⟩ := exists_glue f σ hσ hOiso g hcov (fun i ↦ smallEquiv _ (x i).1) hx₀
    fun V i j a b hab ↦ by
      simpa only [Function.comp_apply, coe_groupMap, smallEquiv_smallSchemePullbackClassHom] using
        congrArg (smallEquiv _ ∘ Subtype.val) (hx V i j a b hab)
  obtain ⟨c₀, hc₀, h₀⟩ := exists_section_eq_zero f σ hσ c
  have hc₀' i : DCAG.Picard.schemePullbackClass (bcMap f (g i)) c₀ = smallEquiv _ (x i).1 :=
    (h₀ _ (g i) (by rw [hc i]; exact hx₀ i)).trans (hc i)
  have hiff (t : group f σ hσ T) (i : ι) : groupMap f σ hσ (g i) t = x i ↔
      DCAG.Picard.schemePullbackClass (bcMap f (g i)) (smallEquiv _ t.1) =
        smallEquiv _ (x i).1 := by
    rw [← smallEquiv_smallSchemePullbackClassHom, EmbeddingLike.apply_eq_iff_eq, Subtype.ext_iff,
      coe_groupMap]
  refine ⟨⟨(smallEquiv (bc f T)).symm c₀, ?_⟩, fun i ↦ (hiff _ i).2 ?_, fun t ht ↦ ?_⟩
  · rwa [mem_group_iff, AddEquiv.apply_symm_apply]
  · rw [AddEquiv.apply_symm_apply, hc₀']
  · refine Subtype.ext ((AddEquiv.eq_symm_apply _).2 ?_)
    refine eq_of_section_eq f σ hσ hOiso g hcov _ _ ?_ fun i ↦ ?_
    · rw [hc₀, (mem_group_iff f σ hσ T _).1 t.2]
    · rw [hc₀', (hiff t i).1 (ht i)]

/-- The subfunctor of `Pic_{X/S,σ}` given by subgroups `H T` of `Pic_{X/S,σ}(T)` that are stable
under pullback. -/
def subfunctor (H : ∀ T : Over S, AddSubgroup (group f σ hσ T))
    (hH : ∀ {T U : Over S} (g : T ⟶ U) (x : group f σ hσ U), x ∈ H U →
      groupMap f σ hσ g x ∈ H T) : (Over S)ᵒᵖ ⥤ GrpCat.{u} where
  obj T := GrpCat.of (Multiplicative (H T.unop))
  map g := GrpCat.ofHom (AddMonoidHom.toMultiplicative
    (((groupMap f σ hσ g.unop).comp (H _).subtype).codRestrict _ fun x ↦ hH g.unop x.1 x.2))
  map_id T := by
    refine GrpCat.hom_ext (MonoidHom.ext fun x ↦ ?_)
    exact congrArg Multiplicative.ofAdd (Subtype.ext
      (groupMap_id f σ hσ T.unop (Multiplicative.toAdd x).1))
  map_comp g h := by
    refine GrpCat.hom_ext (MonoidHom.ext fun x ↦ ?_)
    exact congrArg Multiplicative.ofAdd (Subtype.ext
      (groupMap_comp f σ hσ h.unop g.unop (Multiplicative.toAdd x).1))

/-- A presheaf on `Over S` is a Zariski sheaf if compatible families on Zariski covering families
glue uniquely. -/
private theorem isSheaf_zariski_of_existsUnique_glue (F : (Over S)ᵒᵖ ⥤ Type u)
    (h : ∀ {T : Over S} {ι : Type (u + 1)} {U : ι → Over S} (g : ∀ i, U i ⟶ T),
      Presieve.ofArrows (fun i ↦ (U i).left) (fun i ↦ (g i).left) ∈
        Scheme.precoverage @IsOpenImmersion T.left → ∀ x : ∀ i, F.obj (op (U i)),
      (∀ (i j : ι) (V : Over S) (a : V ⟶ U i) (b : V ⟶ U j), a ≫ g i = b ≫ g j →
        F.map a.op (x i) = F.map b.op (x j)) → ∃! t : F.obj (op T), ∀ i, F.map (g i).op t = x i) :
    Presheaf.IsSheaf (Scheme.zariskiTopology.over S) F := by
  rw [isSheaf_iff_isSheaf_of_type, over_toGrothendieck_eq_toGrothendieck_comap_forget,
    Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange]
  intro T R hR
  obtain ⟨ι, U, g, rfl⟩ := R.exists_eq_ofArrows
  rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows] at hR
  rw [Presieve.isSheafFor_arrows_iff]
  exact h g hR

/-- The subfunctor of `Pic_{X/S,σ}` given by subgroups `H T` is a Zariski sheaf if membership in
`H T` can be tested on Zariski coverings of `T` and `𝒪_T ⟶ π_* 𝒪_{X_T}` is an isomorphism for all
`T`, where `π : X_T ⟶ T` is the projection. -/
theorem isSheaf_subfunctor (hOiso : ∀ U : Over S, IsIso (bcProj f U).toLRSHom.toHom.c)
    (H : ∀ T : Over S, AddSubgroup (group f σ hσ T))
    (hH : ∀ {T U : Over S} (g : T ⟶ U) (x : group f σ hσ U), x ∈ H U →
      groupMap f σ hσ g x ∈ H T)
    (hloc : ∀ {T : Over S} {ι : Type (u + 1)} {U : ι → Over S} (g : ∀ i, U i ⟶ T),
      Presieve.ofArrows (fun i ↦ (U i).left) (fun i ↦ (g i).left) ∈
        Scheme.precoverage @IsOpenImmersion T.left →
      ∀ x : group f σ hσ T, (∀ i, groupMap f σ hσ (g i) x ∈ H (U i)) → x ∈ H T) :
    Presheaf.IsSheaf (Scheme.zariskiTopology.over S)
      (subfunctor f σ hσ H hH ⋙ forget GrpCat) := by
  refine isSheaf_zariski_of_existsUnique_glue _ fun {T ι U} g hR x hx ↦ ?_
  obtain ⟨t, ht, huniq⟩ := existsUnique_group_glue f σ hσ hOiso g hR
    (fun i ↦ (Multiplicative.toAdd (x i) : H (U i)))
    (fun V i j a b hab ↦ congrArg (Subtype.val ∘ Multiplicative.toAdd) (hx i j V a b hab))
  have htH : t ∈ H T := hloc g hR t fun i ↦ by rw [ht i]; exact (Multiplicative.toAdd (x i)).2
  refine ⟨Multiplicative.ofAdd ⟨t, htH⟩, fun i ↦ ?_, fun t' ht' ↦ ?_⟩
  · exact congrArg Multiplicative.ofAdd (Subtype.ext (ht i))
  · exact congrArg Multiplicative.ofAdd (Subtype.ext (huniq _ fun i ↦ congrArg
      (Subtype.val ∘ Multiplicative.toAdd) (ht' i)))

/-- **The rigidified Picard functor is a Zariski sheaf** if `𝒪_T ⟶ π_* 𝒪_{X_T}` is an isomorphism
for all `T`, where `π : X_T ⟶ T` is the projection. -/
theorem isSheaf_functor (hOiso : ∀ U : Over S, IsIso (bcProj f U).toLRSHom.toHom.c) :
    Presheaf.IsSheaf (Scheme.zariskiTopology.over S) (functor f σ hσ ⋙ forget GrpCat) := by
  refine isSheaf_zariski_of_existsUnique_glue _ fun {T ι U} g hR x hx ↦ ?_
  obtain ⟨t, ht, huniq⟩ := existsUnique_group_glue f σ hσ hOiso g hR
    (fun i ↦ Multiplicative.toAdd (x i))
    (fun V i j a b hab ↦ congrArg Multiplicative.toAdd (hx i j V a b hab))
  exact ⟨Multiplicative.ofAdd t, fun i ↦ congrArg Multiplicative.ofAdd (ht i),
    fun t' ht' ↦ congrArg Multiplicative.ofAdd
      (huniq _ fun i ↦ congrArg Multiplicative.toAdd (ht' i))⟩

end DCAG.RigidifiedPicard

end
