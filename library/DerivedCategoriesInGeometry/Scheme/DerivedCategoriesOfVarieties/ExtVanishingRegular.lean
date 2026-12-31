/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/ExtVanishingRegular.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.ClosedSubsetCodimensionBound
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.InternalHomInjectiveSections
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.SeparatedCohomologyHomVanishing
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.SheafExtLocalVanishing
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.SupportedSheafCohomologyVanishing
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Preliminaries.ModulesOnSites.Sheaf.ULiftFiniteColimits
public import Preliminaries.Topology.Compact.LocallyQuasiCompact
public import SchemeTheory.ConstructionsOfSchemes.CoherentAbelian.SchemeModules
public import SchemeTheory.EtaleCohomology.Curves.ClosedPointCodimension
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import SchemeTheory.PropertiesOfSchemes.Serre

/-!
# Ext groups on a regular Noetherian scheme vanish above the dimension

Let `X` be a regular Noetherian scheme of finite dimension `d`. For a coherent `𝒪_X`-module `F` and
any `𝒪_X`-module `G`, `Ext^n_X(F, G) = 0` for every `n > d`. Consequently there are no nonzero
morphisms from a bounded complex with coherent cohomology in degrees `≥ a + d` to one in degrees `<
a`.

## Main results

* `AlgebraicGeometry.subsingleton_ext_of_isRegular`,
  `AlgebraicGeometry.subsingleton_zExt_of_isRegular`: the vanishing of Ext groups, for `Abelian.Ext`
  and `Abelian.zExt`.
* `AlgebraicGeometry.subsingleton_hom_of_homology_separated_of_isRegular`: the vanishing of
  morphisms.

## References

* [Stacks Project, Tag 0FZ3](https://stacks.math.columbia.edu/tag/0FZ3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Abelian
open DCAG.SheafHomInjective DCAG.SupportedVanishing

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-- The underlying abelian sheaf of a module that vanishes near `x` has zero stalk at `x`. -/
theorem isZero_stalk_toSheaf_of_vanishesOn
    {E : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)} {U : X.Opens}
    (h : VanishesOn E U) {x : X} (hx : x ∈ U) :
    IsZero (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := X.toTopCat)
      ((SheafOfModules.toSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)).obj E).obj x) := by
  refine AddCommGrpCat.isZero_iff_subsingleton.2 ⟨fun a b ↦ ?_⟩
  suffices ∀ m : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) E.val.presheaf x, m = 0 by
    rw [this a, this b]
  intro m
  obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq E.val.presheaf m
  rw [← TopCat.Presheaf.germ_res_apply E.val.presheaf (homOfLE (inf_le_left : V ⊓ U ≤ V)) x
    ⟨hxV, hx⟩ s, h (V ⊓ U) inf_le_right (E.val.presheaf.map (homOfLE inf_le_left).op s)]
  exact map_zero _

/-- An abelian sheaf all of whose stalks vanish is zero. -/
theorem isZero_of_isZero_stalk (E : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (h : ∀ x : X,
      IsZero (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := X.toTopCat) E.obj x)) :
    IsZero E := by
  rw [IsZero.iff_id_eq_zero]
  apply Sheaf.hom_ext
  ext V s
  change s = 0
  refine TopCat.Presheaf.section_ext (C := AddCommGrpCat.{u}) (X := X.toTopCat) E V.unop s 0
    fun x hx ↦ ?_
  have := AddCommGrpCat.isZero_iff_subsingleton.1 (h x)
  exact Subsingleton.elim _ _

/-- On a scheme of dimension `d` every local ring has a finite dimension `n ≤ d`. -/
private theorem exists_ringKrullDim_stalk_eq {d : ℕ} (hd : topologicalKrullDim X = d) (y : X) :
    ∃ n : ℕ, n ≤ d ∧ ringKrullDim (X.presheaf.stalk y) = n := by
  have h₁ := coheight_le_topologicalKrullDim y
  rw [hd] at h₁
  have h₂ : Order.coheight y ≤ (d : ℕ∞) := by exact_mod_cast h₁
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top d) h₂)
  refine ⟨n, by exact_mod_cast hn ▸ h₂, ?_⟩
  exact (ringKrullDim_stalk_eq_coheight y).trans (congrArg WithBot.some hn.symm)

/-- On a regular scheme of finite dimension, for `F` coherent and `I^•` an injective
resolution of `G`, the stalks of `𝓔xt^q(F, G) = H^q(𝓗om(F, I^•))` vanish outside a closed subset
whose points have local rings of dimension at least `q`. -/
private theorem exists_isClosed_isZero_stalk_homology_cx (hX : IsRegular X) {d : ℕ}
    (hd : topologicalKrullDim X = d)
    (F G : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf))
    (hF : SheafOfModules.IsCoherent F) (Res : InjectiveResolution G) (q : ℕ) :
    ∃ Z : Set X, IsClosed Z ∧ (∀ z ∈ Z, (q : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk z)) ∧
      ∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := X.toTopCat)
        ((SheafOfModules.toSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)).obj
          ((cx X.sheaf F Res.cocomplex).homology q)).obj x) := by
  have hreg := ((isRegular_tfae X).out 1 2).1 hX
  have : IsLocallyNoetherian X := hreg.1
  have := hF
  choose n _ hn using exists_ringKrullDim_stalk_eq hd
  choose U hyU hU using fun y : X ↦
    have := hreg.2 y
    exists_vanishesOn_homology_of_hasProjectiveDimensionLT Res y (n y) F ⊤
      (DCAG.SheafOfModules.isCoherentOn_of_isCoherent F ⊤) trivial
      (hasProjectiveDimensionLE_stalk y (hn y).le _)
  let W : X.Opens := ⨆ y : {y : X // n y < q}, U y.1
  refine ⟨(W : Set X)ᶜ, W.isOpen.isClosed_compl, fun z hz ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hn z]
    by_contra hlt
    exact hz (Opens.mem_iSup.2 ⟨⟨z, not_le.1 fun h ↦ hlt (by exact_mod_cast h)⟩, hyU z⟩)
  · obtain ⟨⟨y, hy⟩, hxy⟩ := Opens.mem_iSup.1 (not_not.1 hx)
    have h := hU y (q - n y - 1)
    rw [show q - n y - 1 + n y + 1 = q by lia] at h
    exact isZero_stalk_toSheaf_of_vanishesOn h hxy

/-- On a regular Noetherian scheme of dimension `d`, for `F` coherent and `I^•` an injective
resolution of `G`, `H^k(X, 𝓔xt^q(F, G)) = 0` whenever `d < k + q`. -/
theorem subsingleton_ext_homology_cx_of_isRegular [IsNoetherian X] (hX : IsRegular X) (d : ℕ)
    (hd : topologicalKrullDim X = d)
    (F G : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf))
    (hF : SheafOfModules.IsCoherent F) (Res : InjectiveResolution G)
    [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
    (q k : ℕ) (hqk : d < k + q) :
    Subsingleton (Ext.{u} (constZ X.toTopCat)
      ((SheafOfModules.toSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)).obj
        ((cx X.sheaf F Res.cocomplex).homology q)) k) := by
  obtain ⟨Z, hZ, hq, hvan⟩ := exists_isClosed_isZero_stalk_homology_cx hX hd F G hF Res q
  by_cases hqd : q ≤ d
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by lia⟩
    have : NoetherianSpace X.toTopCat := inferInstanceAs (NoetherianSpace X)
    exact subsingleton_ext_of_isZero_stalk (X := X.toTopCat) Z hZ
      (topologicalKrullDim_le_sub_of_le_ringKrullDim_stalk hd hZ hq) _ hvan k' (by lia)
  · refine DCAG.ExtCycles.subsingleton_ext_of_isZero _
      (isZero_of_isZero_stalk _ fun x ↦ hvan x fun hx ↦ hqd ?_) k
    obtain ⟨n, hnd, hn⟩ := exists_ringKrullDim_stalk_eq hd x
    have := hq x hx
    rw [hn] at this
    exact (by exact_mod_cast this : q ≤ n).trans hnd

/-- The section of `𝓗om(A, I)` given by the zero morphism is zero. -/
theorem sectionOf_zero {A I : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)}
    (U : X.Opens) : sectionOf U (0 : A ⟶ I) = 0 :=
  PresheafOfModules.hom_ext fun _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

/-- Let `K` be a complex of `𝒪_X`-modules with flasque terms such that `H^k(X, H^q(K)) = 0` for
`d < k + q`. Then every cocycle of degree `m + 1 > d` in the global sections of `K` is a
coboundary. -/
private theorem exists_comp_d_eq_toSheaf_of_isFlasque
    (K : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)) ℕ)
    [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})] (d : ℕ)
    (hK : ∀ q, TopCat.Sheaf.IsFlasque (X := X.toTopCat) ((SheafOfModules.toSheaf _).obj (K.X q)))
    (hH : ∀ q k : ℕ, d < k + q → Subsingleton
      (Ext.{u} (constZ X.toTopCat) ((SheafOfModules.toSheaf _).obj (K.homology q)) k))
    (m : ℕ) (hm : d < m + 1)
    (φ : constZ X.toTopCat ⟶ (((SheafOfModules.toSheaf _).mapHomologicalComplex _).obj K).X (m + 1))
    (hφ : φ ≫ (((SheafOfModules.toSheaf _).mapHomologicalComplex _).obj K).d (m + 1) (m + 2) = 0) :
    ∃ ψ, ψ ≫ (((SheafOfModules.toSheaf _).mapHomologicalComplex _).obj K).d m (m + 1) = φ := by
  let T := SheafOfModules.toSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)
  have : PreservesFiniteColimits T := DCAG.SheafOfModules.toSheaf_preservesFiniteColimits _
  have : T.PreservesHomology := inferInstance
  let C := (T.mapHomologicalComplex _).obj K
  have hC : ∀ q k : ℕ, Subsingleton (Ext.{u} (constZ X.toTopCat) (C.X q) (k + 1)) :=
    fun q k ↦ @subsingleton_ext_of_isFlasque X.toTopCat _ k (C.X q) (hK q)
  have hC' : ∀ q k : ℕ, d < k + q →
      Subsingleton (Ext.{u} (constZ X.toTopCat) (C.homology q) k) :=
    fun q k hqk ↦ DCAG.ExtCycles.subsingleton_ext_of_iso _ ((K.sc q).mapHomologyIso T).symm
      (hH q k hqk)
  exact DCAG.ExtCycles.exists_comp_d_eq_of_subsingleton_ext_homology (constZ X.toTopCat) C d
    hC hC' m hm φ hφ

/-- On a regular Noetherian scheme of dimension `d`, `Ext^{m+1}(F, G) = 0` for `F` coherent, `G`
arbitrary and `d < m + 1`. -/
theorem subsingleton_ext_of_isRegular [IsNoetherian X] (hX : IsRegular X) (d : ℕ)
    (hd : topologicalKrullDim X = d)
    (F G : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf))
    (hF : SheafOfModules.IsCoherent F)
    [HasExt.{u} (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf))]
    (m : ℕ) (hm : d < m + 1) :
    Subsingleton (Ext.{u} F G (m + 1)) := by
  have : EnoughInjectives
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)) :=
    IsGrothendieckAbelian.enoughInjectives
  let Res := injectiveResolution G
  let C := ((SheafOfModules.toSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)
    ).mapHomologicalComplex _).obj (cx X.sheaf F Res.cocomplex)
  refine (DCAG.ExtCycles.subsingleton_ext_iff_forall_cycle_boundary_of_isLimit F Res.cocomplex
    (hw := Res.ι_f_zero_comp_complex_d)
    Res.isLimitKernelFork Res.cocomplex_exactAt_succ
    (fun q k ↦ ⟨fun a b ↦ (Ext.eq_zero_of_injective a).trans
      (Ext.eq_zero_of_injective b).symm⟩) m).2 fun φ hφ ↦ ?_
  let φAb : constZ X.toTopCat ⟶ C.X (m + 1) := (homConstAddEquiv _).symm (sectionOf ⊤ φ)
  have e : homConstAddEquiv _ φAb = sectionOf ⊤ φ := AddEquiv.apply_symm_apply _ _
  have hφAb : φAb ≫ C.d (m + 1) (m + 2) = 0 := by
    apply (homConstAddEquiv _).injective
    rw [homConstAddEquiv_comp, e, map_zero]
    change sectionOf ⊤ (φ ≫ Res.cocomplex.d (m + 1) (m + 2)) = 0
    rw [hφ, sectionOf_zero]
  let : HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
    IsGrothendieckAbelian.hasExt _
  obtain ⟨ψAb, hψAb⟩ := exists_comp_d_eq_toSheaf_of_isFlasque (cx X.sheaf F Res.cocomplex) d
    (fun q ↦ isFlasque_toSheaf_internalHom (O := X.sheaf) F (Res.cocomplex.X q))
    (subsingleton_ext_homology_cx_of_isRegular hX d hd F G hF Res) m hm φAb hφAb
  obtain ⟨ψ, hψ⟩ := sectionOf_top_surjective (A := F) (I := Res.cocomplex.X m)
    (homConstAddEquiv _ ψAb)
  refine ⟨ψ, sectionOf_top_injective ?_⟩
  have h := congrArg (homConstAddEquiv _) hψAb
  rwa [homConstAddEquiv_comp, ← hψ, e] at h

universe w

/-- **[Stacks, Tag 0FZ3], part (1).** Let `X` be a regular Noetherian scheme of dimension `d`, `F` a
coherent `𝒪_X`-module and `G` any `𝒪_X`-module. Then `Ext^n_X(F, G) = 0` for every `n > d`. -/
@[stacks 0FZ3 "part (1), for any module G"]
theorem subsingleton_zExt_of_isRegular (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules]
    [IsNoetherian X] (hX : IsRegular X)
    (d : ℕ) (hd : topologicalKrullDim X = (d : WithBot ℕ∞)) (F G : X.Modules)
    (hF : F.IsCoherent) (n : ℤ) (hn : (d : ℤ) < n) : Subsingleton (Abelian.zExt F G n) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = ((m + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by lia⟩
  let : HasExt.{u} (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)) :=
    IsGrothendieckAbelian.hasExt _
  have h : Subsingleton (Abelian.Ext.{u} F G (m + 1)) :=
    subsingleton_ext_of_isRegular hX d hd F G hF m (by lia)
  exact (Abelian.Ext.homEquiv (X := F) (Y := G) (n := m + 1)).symm.subsingleton

/-- **[Stacks, Tag 0FZ3], part (2).** Let `X` be a regular Noetherian scheme of dimension `d`, `K`
and `L` objects of `D^b_{Coh}(𝒪_X)` and `a` an integer. If `H^i(K) = 0` for `i < a + d` and `H^i(L)
= 0` for `i ≥ a`, then `Hom_X(K, L) = 0`. -/
@[stacks 0FZ3 "part (2)"]
theorem subsingleton_hom_of_homology_separated_of_isRegular (X : Scheme.{u})
    [HasDerivedCategory.{w} X.Modules] [IsNoetherian X]
    (hX : IsRegular X) (d : ℕ) (hd : topologicalKrullDim X = (d : WithBot ℕ∞))
    (K L : DerivedCategory X.Modules) (a : ℤ)
    (hKb : DerivedCategory.TStructure.t.bounded K)
    (hLb : DerivedCategory.TStructure.t.bounded L)
    (hKcoh : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj K).IsCoherent)
    (hLcoh : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj L).IsCoherent)
    (hK : ∀ i : ℤ, i < a + d → IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj K))
    (hL : ∀ i : ℤ, a ≤ i → IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj L)) :
    Subsingleton (K ⟶ L) :=
  DCAG.SeparatedCohomology.subsingleton_hom_of_isGE_of_isLE (fun M : X.Modules ↦ M.IsCoherent) d
    (fun F G hF _ n hn ↦ subsingleton_zExt_of_isRegular X hX d hd F G hF n hn)
    K L a hKb hLb hKcoh hLcoh ((K.isGE_iff (a + d)).2 hK)
    ((L.isLE_iff (a - 1)).2 fun i hi ↦ hL i (by lia))

end AlgebraicGeometry
