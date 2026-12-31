/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteTypeSubmoduleQcqs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, documentation, imports and
proofs revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FiniteTypeSubmoduleSquareExtension
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.OpenEnlargement
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.QcqsInduction
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.EtaleCoveringAffineMemberCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactQuasiSeparatedOverAffine
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomologyFilteredColimits

/-!
# Quasi-coherent modules are directed colimits of submodules of finite type

Let `X` be a quasi-compact and quasi-separated algebraic space and `M` a quasi-coherent
`𝒪_X`-module. Finitely many sections of `M` over affine étale charts lie in a quasi-coherent
submodule of finite type, and `M` is the directed colimit of its quasi-coherent submodules of finite
type.

## Main results

* `AlgebraicGeometry.Space.exists_isFiniteType_submodule_mem_of_qcqs`: finitely many sections of a
  quasi-coherent module over affine étale charts of a quasi-compact quasi-separated algebraic space
  lie in a quasi-coherent submodule of finite type.
* `Space.isFiltered_and_nonempty_isColimit_finiteTypeQuasicoherentSubobjectCocone_of_qcqs`: on a
  quasi-compact and quasi-separated algebraic space, a quasi-coherent module is the filtered colimit
  of its quasi-coherent submodules of finite type.

## References

* [Stacks Project, Tag 0829](https://stacks.math.columbia.edu/tag/0829)
* [Stacks Project, Tag 08GP](https://stacks.math.columbia.edu/tag/08GP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite DCAG.SheafOfModules.ImageSubsheaf

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Sections over affine charts as combinations of sections over a terminal chart -/

/-- Finitely many sections of a quasi-coherent module over affine charts are combinations of
restrictions of finitely many sections over a terminal affine chart ([[Stacks Project, Tag 03DX]
(2)]). -/
theorem exists_fin_mem_span_chartRestrictLinear_of_isTerminal
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}
    (M : Modules.{u, u} B S hS F hF) (hM : M.IsQuasicoherentOnSite) {T₀ : SmallEtale B S hS F}
    (hT₀ : IsTerminal T₀) (hT₀a : IsAffine (chartScheme T₀)) {ι : Type*} [Finite ι]
    (T : ι → SmallEtale B S hS F) (hT : ∀ i, IsAffine (chartScheme (T i)))
    (s : ∀ i, M.val.obj (op (T i))) :
    ∃ (n : ℕ) (c : Fin n → M.val.obj (op T₀)), ∀ i, s i ∈ Submodule.span
      (chartRing B S hS F hF (T i)) (Set.range fun l ↦ chartRestrictLinear M (hT₀.from (T i)) (c
          l)) := by
  classical
  have hz : ∀ i, ∃ z, sectionsBaseChange M (hT₀.from (T i)) z = s i := fun i ↦
    (bijective_sectionsBaseChange_of_isQuasicoherentOnSite B S hS F hF M hM hT₀a (hT i)
      (hT₀.from (T i))).2 (s i)
  choose z hz using hz
  have hP : ∀ i, ∃ P : Finset (chartRing B S hS F hF (T i) × M.val.obj (op T₀)),
      let := chartAlgebra (hF := hF) (hT₀.from (T i))
      z i = P.sum fun p ↦ p.1 ⊗ₜ[chartRing B S hS F hF T₀] p.2 := fun i ↦ by
    let := chartAlgebra (hF := hF) (hT₀.from (T i))
    exact TensorProduct.exists_finset (z i)
  choose P hP using hP
  have := Fintype.ofFinite ι
  let Fall : Finset (M.val.obj (op T₀)) := Finset.univ.biUnion fun i ↦ (P i).image Prod.snd
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Fall
  refine ⟨n, fun l ↦ (e.symm l).1, fun i ↦ ?_⟩
  rw [← hz, hP, map_sum]
  refine Submodule.sum_mem _ fun p hp ↦ ?_
  rw [sectionsBaseChange_tmul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨e ⟨p.2, ?_⟩, ?_⟩)
  · exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hp⟩
  · simp

/-- Membership of a restricted section in a submodule is stable under further restriction. -/
private theorem map_comp_mem_submodule {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {hF : IsAlgebraicSpace B S hS F} {M : Modules.{u, u} B S hS F hF} (N : M.Submodule)
    {A Y Z : SmallEtale B S hS F} (g : A ⟶ Y) (h : Z ⟶ A) {x : M.val.obj (op Y)}
    (hx : M.val.map g.op x ∈ N.obj (op A)) : M.val.map (h ≫ g).op x ∈ N.obj (op Z) :=
  mem_of_eq_of_mem (ConcreteCategory.congr_hom (M.val.map_comp g.op h.op) x) (N.map_mem h.op hx)

/-! ### The property proved by induction -/

variable (B S hS) in
/-- The property of an algebraic space `Y` that finitely many sections of a quasi-coherent module
over affine charts lie in a quasi-coherent submodule of finite type. -/
def HasFiniteTypeSubmoduleCapture (Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hY : IsAlgebraicSpace B S hS Y) : Prop :=
  ∀ (M : Modules.{u, u} B S hS Y hY), M.IsQuasicoherentOnSite →
    ∀ (ι : Type u) [Finite ι] (T : ι → SmallEtale B S hS Y),
      (∀ i, IsAffine (chartScheme (T i))) → ∀ s : ∀ i, M.val.obj (op (T i)),
        ∃ N : M.Submodule, N.toSheafOfModules.IsQuasicoherentOnSite ∧
          N.toSheafOfModules.IsFiniteTypeOnSite ∧ ∀ i, s i ∈ N.obj (op (T i))

/-- An affine algebraic space has the property `HasFiniteTypeSubmoduleCapture`. -/
theorem hasFiniteTypeSubmoduleCapture_of_isAffineSpace {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hY : IsAlgebraicSpace B S hS Y) (hYa : IsAffineSpace B S hS Y) :
    HasFiniteTypeSubmoduleCapture B S hS Y hY := fun M hM _ _ T hT s ↦
  exists_isFiniteType_submodule_mem_of_isAffineSpace hYa M hM T hT s

/-! ### Affine charts of the two members of an elementary distinguished square -/

section Square

variable {W : AlgebraicSpaces B S hS} {Ve : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : Ve ⟶ W.1}
  (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)

/-- A finite family with members in two types is divided into a family in the first and a family in
the second. -/
private theorem exists_split_family {κ : Type} [Finite κ] {β : ULift.{u} Bool → Type*}
    (b : κ → ULift.{u} Bool) (x : ∀ k, β (b k)) :
    ∃ (κ₀ κ₁ : Type) (_ : Finite κ₀) (_ : Finite κ₁) (x₀ : κ₀ → β ⟨true⟩) (x₁ : κ₁ → β ⟨false⟩),
      ∀ P : (Σ i, β i) → Prop, (∀ j, P ⟨_, x₀ j⟩) → (∀ j, P ⟨_, x₁ j⟩) → ∀ k, P ⟨b k, x k⟩ := by
  refine ⟨{k // b k = ⟨true⟩}, {k // b k = ⟨false⟩}, inferInstance, inferInstance,
    fun k ↦ k.2 ▸ x k.1, fun k ↦ k.2 ▸ x k.1, fun P h₀ h₁ k ↦ ?_⟩
  have key {i} (h : b k = i) : (⟨i, h ▸ x k⟩ : Σ i, β i) = ⟨b k, x k⟩ := by
    subst h
    rfl
  obtain h | h : b k = ⟨true⟩ ∨ b k = ⟨false⟩ := by
    rcases b k with ⟨_ | _⟩ <;> simp
  · exact key h ▸ h₀ ⟨k, h⟩
  · exact key h ▸ h₁ ⟨k, h⟩

/-- An affine chart of the target of an elementary distinguished square is covered by finitely many
affine charts of its open member and of its étale member. -/
theorem exists_finite_affine_eds_charts_covering (T : SmallEtale B S hS W.1)
    (hT : IsAffine (chartScheme T)) :
    ∃ (κ₀ κ₁ : Type) (_ : Finite κ₀) (_ : Finite κ₁)
      (E₀ : κ₀ → SmallEtale B S hS (edsOpen B S hS hsq).1)
      (g₀ : ∀ k, (smallEtalePostcomp B S hS (edsOpenHom B S hS hsq)
        (isEtale_edsOpenHom B S hS hsq)).obj (E₀ k) ⟶ T)
      (E₁ : κ₁ → SmallEtale B S hS (edsEtale B S hS hsq).1)
      (g₁ : ∀ k, (smallEtalePostcomp B S hS (edsEtaleHom B S hS hsq)
        (isEtale_edsEtaleHom B S hS hsq)).obj (E₁ k) ⟶ T),
      (∀ k, IsAffine (chartScheme (E₀ k))) ∧ (∀ k, IsAffine (chartScheme (E₁ k))) ∧
        Sieve.ofArrows _ g₀ ⊔ Sieve.ofArrows _ g₁ ∈ SmallEtale.topology B S hS W.1 T := by
  classical
  let Y := edsMember B S hS hsq Uo hsq.isOpenSubspace
  let f := edsMemberHom B S hS hsq Uo hsq.isOpenSubspace
  have hf := isEtale_edsMemberHom B S hS hsq Uo hsq.isOpenSubspace
  have hsurj : ∀ x : points B S hS W.1, ∃ i, ∃ y : points B S hS (Y i).1,
      pointsMap B S hS (Y i).1 (f i).hom y = x := fun x ↦ by
    have hx : x ∈ ⋃ i, Set.range (pointsMap B S hS (Y i).1 (f i).hom) :=
      (isEtaleCovering_edsMember hsq).jointly_surjective.symm ▸ Set.mem_univ x
    exact Set.mem_iUnion.1 hx
  obtain ⟨κ, _, b, E, g, hEa, hcov⟩ := exists_finite_affine_member_charts_covering B S hS
    Y f hf hsurj T hT
  obtain ⟨κ₀, κ₁, _, _, x₀, x₁, hx⟩ := exists_split_family (β := fun i ↦
    {p : Σ E' : SmallEtale B S hS (Y i).1, (smallEtalePostcomp B S hS (f i) (hf i)).obj E' ⟶ T //
      IsAffine (chartScheme p.1)}) b fun k ↦ ⟨⟨E k, g k⟩, hEa k⟩
  refine ⟨κ₀, κ₁, inferInstance, inferInstance, fun k ↦ (x₀ k).1.1, fun k ↦ (x₀ k).1.2,
    fun k ↦ (x₁ k).1.1, fun k ↦ (x₁ k).1.2, fun k ↦ (x₀ k).2, fun k ↦ (x₁ k).2,
    (SmallEtale.topology B S hS W.1).superset_covering ?_ hcov⟩
  rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
  exact hx (fun p ↦ Sieve.arrows _ p.2.1.2) (fun k ↦ Or.inl (Sieve.ofArrows_mk _ _ k))
    fun k ↦ Or.inr (Sieve.ofArrows_mk _ _ k)

local notation "φU" => edsOpenHom B S hS hsq
local notation "hφU" => isEtale_edsOpenHom B S hS hsq
local notation "φV" => edsEtaleHom B S hS hsq
local notation "hφV" => isEtale_edsEtaleHom B S hS hsq

/-- Let `(U ⊂ W, V ⟶ W)` be an elementary distinguished square and `K` a submodule of an
`𝒪_W`-module `M`. A section of `M` over a chart covered by charts of `U` and of `V` lies in `K` if
its restrictions to these charts lie in the restrictions of `K` to `U` and to `V`. -/
private theorem mem_of_mem_etaleSubmoduleRestrict {M : Modules.{u, u} B S hS W.1 W.2}
    (K : M.Submodule) {T : SmallEtale B S hS W.1} (s : M.val.obj (op T)) {κ₀ κ₁ : Type}
    {E₀ : κ₀ → SmallEtale B S hS (edsOpen B S hS hsq).1}
    {g₀ : ∀ k, (smallEtalePostcomp B S hS φU hφU).obj (E₀ k) ⟶ T}
    {E₁ : κ₁ → SmallEtale B S hS (edsEtale B S hS hsq).1}
    {g₁ : ∀ k, (smallEtalePostcomp B S hS φV hφV).obj (E₁ k) ⟶ T}
    (hcov : Sieve.ofArrows _ g₀ ⊔ Sieve.ofArrows _ g₁ ∈ SmallEtale.topology B S hS W.1 T)
    (h₀ : ∀ k, M.val.map (g₀ k).op s ∈ (etaleSubmoduleRestrict B S hS φU hφU K).obj (op (E₀ k)))
    (h₁ : ∀ k, M.val.map (g₁ k).op s ∈ (etaleSubmoduleRestrict B S hS φV hφV K).obj (op (E₁ k))) :
    s ∈ K.obj (op T) := by
  refine K.isSheaf s ((SmallEtale.topology B S hS W.1).superset_covering ?_ hcov)
  rintro Z f (hf | hf)
  · obtain ⟨k, h, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hf
    exact map_comp_mem_submodule K (g₀ k) h
      ((mem_etaleSubmoduleRestrict_obj B S hS φU hφU K (E₀ k) _).1 (h₀ k))
  · obtain ⟨k, h, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hf
    exact map_comp_mem_submodule K (g₁ k) h
      ((mem_etaleSubmoduleRestrict_obj B S hS φV hφV K (E₁ k) _).1 (h₁ k))

variable {M : Modules.{u, u} B S hS W.1 W.2} {TV : SmallEtale B S hS Ve} (hTV : IsTerminal TV)
  {κO : Type u} [Finite κO] (O : κO → SmallEtale B S hS Ve) (ιO : ∀ j, O j ⟶ edsOverPart hsq TV)
  (hOa : ∀ j, IsAffine (chartScheme (O j)))
  (hcovO : Sieve.ofArrows O ιO ∈ SmallEtale.topology B S hS Ve (edsOverPart hsq TV))
  (cO : ∀ j, yoneda.obj (O j).1.left ⟶ Uo.toFunctor) (hcO : ∀ j, cO j ≫ Uo.ι = (O j).1.hom ≫ fV)
  {n : ℕ} (c : Fin n → ((etaleModulePullback B S hS (edsEtaleHom B S hS hsq)
    (isEtale_edsEtaleHom B S hS hsq)).obj M).val.obj (op TV))

include hTV hOa hcovO cO hcO in
/-- Let `(U ⊂ W, V ⟶ W)` be an elementary distinguished square such that `U` has the property
`HasFiniteTypeSubmoduleCapture`. Given finitely many sections of a quasi-coherent module `M` over
affine charts of `U` and finitely many sections over `V`, there is a quasi-coherent submodule `N₀`
of finite type of `M|_U` which contains the former, and whose pushforward contains the latter. -/
private theorem exists_submodule_edsOpen_mem (hM : M.IsQuasicoherentOnSite)
    (hU : HasFiniteTypeSubmoduleCapture B S hS Uo.toFunctor hsq.isOpenSubspace.1)
    {κ : Type u} [Finite κ] (E : κ → SmallEtale B S hS (edsOpen B S hS hsq).1)
    (hE : ∀ k, IsAffine (chartScheme (E k)))
    (x : ∀ k, ((etaleModulePullback B S hS φU hφU).obj M).val.obj (op (E k))) :
    ∃ N₀ : ((etaleModulePullback B S hS φU hφU).obj M).Submodule,
      N₀.toSheafOfModules.IsQuasicoherentOnSite ∧ N₀.toSheafOfModules.IsFiniteTypeOnSite ∧
      (∀ k, x k ∈ N₀.obj (op (E k))) ∧ ∀ m, c m ∈ (etaleSubmoduleRestrict B S hS φV hφV
        (etaleSubmodulePushforward B S hS φU hφU N₀)).obj (op TV) := by
  obtain ⟨N₀, hN₀q, hN₀f, hN₀⟩ := hU ((etaleModulePullback B S hS φU hφU).obj M)
    (isQuasicoherentOnSite_etaleModulePullback B S hS _ _ M hM) (κ ⊕ (Fin n × κO))
    (Sum.elim E fun q ↦ edsOpenChartOfFactor hsq (O q.2) (cO q.2) (hcO q.2))
    (by rintro (k | q); exacts [hE k, hOa q.2])
    (Sum.rec x fun q ↦ edsReadOnOpen hsq (O q.2) (cO q.2) (hcO q.2)
      (((etaleModulePullback B S hS φV hφV).obj M).val.map (hTV.from (O q.2)).op (c q.1)))
  refine ⟨N₀, hN₀q, hN₀f, fun k ↦ hN₀ (.inl k), fun m ↦
    mem_etaleSubmoduleRestrict_etaleSubmodulePushforward_of_forall hsq N₀ hTV O ιO hcovO (c m)
      fun j Q p h ↦ ?_⟩
  have hO := (mem_etaleSubmoduleRestrict_etaleSubmodulePushforward_iff_of_factor hsq N₀ (O j)
    (cO j) (hcO j) (((etaleModulePullback B S hS φV hφV).obj M).val.map (hTV.from (O j)).op
      (c m))).2 (hN₀ (.inr (m, j)))
  obtain rfl : p = h ≫ hTV.from (O j) := hTV.hom_ext _ _
  exact map_comp_mem_submodule _ _ h hO

include hTV hOa hcovO hcO in
/-- Let `(U ⊂ W, V ⟶ W)` be an elementary distinguished square with `V` affine and `N₀` a
quasi-coherent submodule of finite type of `M|_U`. If finitely many sections of `M` over `V` lie in
the pushforward of `N₀`, then `N₀` is the restriction of a quasi-coherent submodule of finite type
of `M` whose restriction to `V` contains these sections. -/
private theorem exists_submodule_etaleSubmoduleRestrict_eq (hM : M.IsQuasicoherentOnSite)
    (hVqs : IsAbsolutelyQuasiSeparated B S hS Ve)
    (hTVa : IsAffine (chartScheme TV))
    (N₀ : ((etaleModulePullback B S hS φU hφU).obj M).Submodule)
    (hN₀q : N₀.toSheafOfModules.IsQuasicoherentOnSite)
    (hN₀f : N₀.toSheafOfModules.IsFiniteTypeOnSite)
    (hc : ∀ m, c m ∈ (etaleSubmoduleRestrict B S hS φV hφV
      (etaleSubmodulePushforward B S hS φU hφU N₀)).obj (op TV)) :
    ∃ K : M.Submodule, K.toSheafOfModules.IsQuasicoherentOnSite ∧
      K.toSheafOfModules.IsFiniteTypeOnSite ∧ etaleSubmoduleRestrict B S hS φU hφU K = N₀ ∧
      ∀ m, c m ∈ (etaleSubmoduleRestrict B S hS φV hφV K).obj (op TV) := by
  obtain ⟨N, hNq, hNf, hcN, hNG, hGN⟩ :=
    exists_isFiniteType_le_etaleSubmoduleRestrict_etaleSubmodulePushforward hsq N₀ hVqs hM
      hN₀q hN₀f hTV hTVa O ιO hOa hcovO cO hcO c hc
  have h₁ := (le_etaleSubmoduleRestrict_etaleSubmodulePushforward_iff φU hφU φV hφV N₀ N).2
    fun T' T'' g x hx ↦ hGN T'' (yoneda.map g.hom.left ≫ T'.1.hom)
      ((Category.assoc _ _ _).trans (CostructuredArrow.w g.hom))
      (map_mem_etaleSubmoduleRestrict_etaleSubmodulePushforward hsq N₀ T' T'' g hx)
  have hK := isQuasicoherentOnSite_and_isFiniteTypeOnSite_etaleSubmoduleGlue hsq N₀ N h₁ hNG hN₀q
    hN₀f hNq hNf
  refine ⟨_, hK.1, hK.2, etaleSubmoduleRestrict_edsOpenHom_etaleSubmoduleGlue hsq N₀ N h₁ hNG,
    fun m ↦ ?_⟩
  rw [etaleSubmoduleRestrict_edsEtaleHom_etaleSubmoduleGlue hsq N₀ N h₁ hNG]
  exact hcN m

omit hOa hcovO hcO in
include hTV in
/-- Let `(U ⊂ W, V ⟶ W)` be an elementary distinguished square with `W` quasi-separated, `U`
quasi-compact and `V` affine, such that `U` has the property `HasFiniteTypeSubmoduleCapture`.
Finitely many sections of a quasi-coherent module over affine charts of `U` and finitely many
sections over `V` lie in one quasi-coherent submodule of finite type. -/
private theorem exists_submodule_mem_of_isTerminal (hM : M.IsQuasicoherentOnSite)
    (hWqs : IsAbsolutelyQuasiSeparated B S hS W.1)
    (hUqc : IsQuasiCompactSpace B S hS Uo.toFunctor)
    (hVqs : IsAbsolutelyQuasiSeparated B S hS Ve) (hTVa : IsAffine (chartScheme TV))
    (hU : HasFiniteTypeSubmoduleCapture B S hS Uo.toFunctor hsq.isOpenSubspace.1)
    {κ : Type u} [Finite κ] (E : κ → SmallEtale B S hS (edsOpen B S hS hsq).1)
    (hE : ∀ k, IsAffine (chartScheme (E k)))
    (x : ∀ k, ((etaleModulePullback B S hS φU hφU).obj M).val.obj (op (E k))) :
    ∃ K : M.Submodule, K.toSheafOfModules.IsQuasicoherentOnSite ∧
      K.toSheafOfModules.IsFiniteTypeOnSite ∧
      (∀ k, x k ∈ (etaleSubmoduleRestrict B S hS φU hφU K).obj (op (E k))) ∧
      ∀ m, c m ∈ (etaleSubmoduleRestrict B S hS φV hφV K).obj (op TV) := by
  obtain ⟨κO, _, O, ιO, hOa, hcovO⟩ :=
    exists_finite_affine_cover_edsOverPart hsq hWqs hUqc _ hTVa
  obtain ⟨cO, hcO⟩ : ∃ cO : ∀ j, yoneda.obj (O j).1.left ⟶ Uo.toFunctor,
      ∀ j, cO j ≫ Uo.ι = (O j).1.hom ≫ fV :=
    ⟨fun j ↦ _, fun j ↦ comp_ι_eq_of_hom (ιO j) (edsOverPart_comp_ι_eq hsq _)⟩
  obtain ⟨N₀, hN₀q, hN₀f, hN₀, hcN₀⟩ := exists_submodule_edsOpen_mem hsq hTV O ιO hOa hcovO cO hcO
    c hM hU E hE x
  obtain ⟨K, hKq, hKf, rfl, hcK⟩ := exists_submodule_etaleSubmoduleRestrict_eq hsq hTV O ιO hOa
    hcovO cO hcO c hM hVqs hTVa N₀ hN₀q hN₀f hcN₀
  exact ⟨K, hKq, hKf, hN₀, hcK⟩

/-- Let `(U ⊂ W, V ⟶ W)` be an elementary distinguished square with `W` quasi-separated, `U`
quasi-compact and `V` affine. If `U` has the property `HasFiniteTypeSubmoduleCapture`, then so does
`W`. -/
theorem hasFiniteTypeSubmoduleCapture_of_isElementaryDistinguishedSquare
    (hWqs : IsAbsolutelyQuasiSeparated B S hS W.1)
    (hUqc : IsQuasiCompactSpace B S hS Uo.toFunctor) (hVa : IsAffineSpace B S hS Ve)
    (hU : HasFiniteTypeSubmoduleCapture B S hS Uo.toFunctor hsq.isOpenSubspace.1) :
    HasFiniteTypeSubmoduleCapture B S hS W.1 W.2 := by
  intro M hM ι _ T hT s
  have hVqs := hVa.isAbsolutelyQuasiSeparated B S hS
  obtain ⟨T₀, hT₀a, ⟨e⟩⟩ := hVa
  have hTV := isTerminalAffineSpaceChart (B := B) (S := S) (hS := hS) e
  have hTVa : IsAffine (chartScheme (affineSpaceChart (B := B) (S := S) (hS := hS) e)) := hT₀a
  choose κ₀ κ₁ hκ₀ hκ₁ E₀ g₀ E₁ g₁ hE₀a hE₁a hcovT using
    fun i ↦ exists_finite_affine_eds_charts_covering hsq (T i) (hT i)
  obtain ⟨n, c, hc⟩ := exists_fin_mem_span_chartRestrictLinear_of_isTerminal
    ((etaleModulePullback B S hS φV hφV).obj M)
    (isQuasicoherentOnSite_etaleModulePullback B S hS _ _ M hM) hTV hTVa
    (fun p : Σ i, κ₁ i ↦ E₁ p.1 p.2) (fun p ↦ hE₁a p.1 p.2)
    (fun p ↦ M.val.map (g₁ p.1 p.2).op (s p.1))
  obtain ⟨K, hKq, hKf, hK, hcK⟩ := exists_submodule_mem_of_isTerminal hsq hTV c hM hWqs hUqc
    hVqs hTVa hU (fun p : Σ i, κ₀ i ↦ E₀ p.1 p.2) (fun p ↦ hE₀a p.1 p.2)
    (fun p ↦ M.val.map (g₀ p.1 p.2).op (s p.1))
  refine ⟨K, hKq, hKf, fun i ↦ ?_⟩
  have h₀ (k : κ₀ i) : M.val.map (g₀ i k).op (s i) ∈
      (etaleSubmoduleRestrict B S hS φU hφU K).obj (op (E₀ i k)) := hK ⟨i, k⟩
  have hspan (k : κ₁ i) := Submodule.span_le.2
    (Set.range_subset_iff.2 fun l ↦ (etaleSubmoduleRestrict B S hS φV hφV K).map_mem
      (hTV.from (E₁ i k)).op (hcK l))
  have h₁ (k : κ₁ i) : M.val.map (g₁ i k).op (s i) ∈
      (etaleSubmoduleRestrict B S hS φV hφV K).obj (op (E₁ i k)) := hspan k (hc ⟨i, k⟩)
  exact mem_of_mem_etaleSubmoduleRestrict hsq K (s i) (hcovT i) h₀ h₁

end Square

/-! ### The conclusion -/

/-- A quasi-compact and quasi-separated algebraic space has the property
`HasFiniteTypeSubmoduleCapture`. -/
theorem hasFiniteTypeSubmoduleCapture_of_qcqs
    (X : AlgebraicSpaces B S hS) (hqc : IsQuasiCompactSpace B S hS X.1)
    (hqs : IsAbsolutelyQuasiSeparated B S hS X.1) :
    HasFiniteTypeSubmoduleCapture B S hS X.1 X.2 :=
  qcqs_induction_on_self B S hS X hqc hqs
    (fun Y _ ↦ ∀ hY : IsAlgebraicSpace B S hS Y, HasFiniteTypeSubmoduleCapture B S hS Y hY)
    (fun _ hV hY ↦ hasFiniteTypeSubmoduleCapture_of_isAffineSpace hY hV)
    (fun _ _ _ _ _ hsq _ hWqs hUqc hVa hU _ _ _ ↦
      hasFiniteTypeSubmoduleCapture_of_isElementaryDistinguishedSquare hsq hWqs hUqc hVa
        (hU hsq.isOpenSubspace.1)) X.2

/-- Finitely many sections of a quasi-coherent module over affine étale charts of a quasi-compact
quasi-separated algebraic space lie in a quasi-coherent submodule of finite type. -/
theorem exists_isFiniteType_submodule_mem_of_qcqs
    (X : AlgebraicSpaces B S hS) (hqc : IsQuasiCompactSpace B S hS X.1)
    (hqs : IsAbsolutelyQuasiSeparated B S hS X.1) (M : Modules.{u, u} B S hS X.1 X.2)
    (hM : M.IsQuasicoherentOnSite) {ι : Type u} [Finite ι] (T : ι → SmallEtale B S hS X.1)
    (hT : ∀ i, IsAffine (chartScheme (T i))) (s : ∀ i, M.val.obj (op (T i))) :
    ∃ N : M.Submodule, N.toSheafOfModules.IsQuasicoherentOnSite ∧
      N.toSheafOfModules.IsFiniteTypeOnSite ∧ ∀ i, s i ∈ N.obj (op (T i)) :=
  hasFiniteTypeSubmoduleCapture_of_qcqs X hqc hqs M hM ι T hT s

/-- A quasi-coherent submodule of finite type is one as a subobject. -/
private theorem finiteTypeQuasicoherentSubobjectProperty_mk_ι {X : AlgebraicSpaces B S hS}
    {F : Modules.{u, u} B S hS X.1 X.2} (N : F.Submodule)
    (hq : N.toSheafOfModules.IsQuasicoherentOnSite) (hf : N.toSheafOfModules.IsFiniteTypeOnSite) :
    finiteTypeQuasicoherentSubobjectProperty B S hS X.1 X.2 F (Subobject.mk N.ι) :=
  have e := Subobject.underlyingIso N.ι
  ⟨SheafOfModules.IsQuasicoherentOnSite.of_iso e.symm hq,
    DCAG.SheafOfModules.isFiniteType_of_isFiniteTypeOnSite _
      (isFiniteTypeOnSite_of_epi B S hS X.1 X.2 e.inv hf)⟩

/-- In a Grothendieck abelian category the supremum of a class `P` of subobjects of `F` is `F` when
every subobject that contains the members of `P` has an epimorphic inclusion. -/
private theorem iSup_fullSubcategory_eq_top {C : Type*} [Category* C] [Abelian C]
    [IsGrothendieckAbelian.{u} C] {F : C} (P : ObjectProperty (Subobject F))
    (h : ∀ S : Subobject F, (∀ G, P G → G ≤ S) → Epi S.arrow) :
    ⨆ G : P.FullSubcategory, G.obj = ⊤ := by
  have := h _ fun G hG ↦ le_iSup (fun G : P.FullSubcategory ↦ G.obj) ⟨G, hG⟩
  have := isIso_of_mono_of_epi (⨆ G : P.FullSubcategory, G.obj).arrow
  exact Subobject.eq_top_of_isIso_arrow _

/-- On a quasi-compact and quasi-separated algebraic space, a quasi-coherent module is the filtered
colimit of its quasi-coherent submodules of finite type. -/
@[stacks 0829, sga "3 VIB 11.10" "more general"]
theorem isFiltered_and_nonempty_isColimit_finiteTypeQuasicoherentSubobjectCocone_of_qcqs
    (X : AlgebraicSpaces B S hS)
    (hqc : IsQuasiCompactSpace B S hS X.1) (hqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    (F : Modules.{u, u} B S hS X.1 X.2) [hF : F.IsQuasicoherentOnSite] :
    IsFiltered (FiniteTypeQuasicoherentSubobject B S hS X.1 X.2 F) ∧
      Nonempty (IsColimit (finiteTypeQuasicoherentSubobjectCocone B S hS X.1 X.2 F)) := by
  classical
  have hfil := isFiltered_finiteTypeQuasicoherentSubobject B S hS X.1 X.2 F
  have hes : EssentiallySmall.{u} (smallEtaleRingedSite B S hS X.1 X.2).C := by
    change EssentiallySmall.{u} (SmallEtale B S hS X.1)
    infer_instance
  have hgr : IsGrothendieckAbelian.{u} (Modules.{u, u} B S hS X.1 X.2) :=
    SheafOfModules.isGrothendieckAbelian_of_essentiallySmall _
  refine ⟨hfil, ⟨isColimitSubobjectCoconeOfISupEqTop _
    (iSup_fullSubcategory_eq_top _ fun Sup hle ↦ ?_)⟩⟩
  refine DCAG.SheafOfModules.EpiMono.epi_of_isLocallySurjective _ ⟨fun {W} x ↦ ?_⟩
  refine (SmallEtale.topology B S hS X.1).superset_covering ?_
    (SmallEtale.ofArrows_openChart_affineOpens_mem B S hS X.1 W)
  rintro _ _ ⟨O', q, _, ⟨O''⟩, rfl⟩
  obtain ⟨N, hNq, hNf, hN⟩ := exists_isFiniteType_submodule_mem_of_qcqs X hqc hqs F hF
    (ι := PUnit) (fun _ ↦ openChart B S hS X.1 W O''.down.1)
    (fun _ ↦ isAffine_chartScheme_openChart B S hS X.1 W O''.down)
    (fun _ ↦ F.val.map (openChartInclusion B S hS X.1 W O''.down.1).op x)
  refine (Presheaf.imageSieve _ x).downward_closed ?_ q
  let u := Subobject.ofMkLE N.ι Sup
    (hle _ (finiteTypeQuasicoherentSubobjectProperty_mk_ι N hNq hNf))
  refine ⟨u.val.app _ ⟨_, hN PUnit.unit⟩, ?_⟩
  have hu : u ≫ Sup.arrow = N.ι := Subobject.ofMkLE_arrow _
  exact congrArg (fun φ : N.toSheafOfModules ⟶ F ↦ φ.val.app _ ⟨_, hN PUnit.unit⟩) hu

end AlgebraicGeometry.Space

end
