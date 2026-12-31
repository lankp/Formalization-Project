/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InvertibleDerivedClauseThreeToTwo.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.CohomologyOfSheaves.InvertibleDerived.IdempotentSplitting
import Preliminaries.CohomologyOfSheaves.InvertibleDerived.ClauseThree
import Preliminaries.CohomologyOfSheaves.InvertibleDerived.LocalCohomology
import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Converse
import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne

/-!
# Locally invertible modules on a ringed space with local stalks

Let $(X, \mathcal O_X)$ be a ringed space whose stalks are local rings.  An $\mathcal O_X$-module
that is invertible on an open subset $U$ is generated freely by one section near every point of $U$.
So the degrees in condition (3) of Stacks 0FPG are locally constant.

## Main results

* `DCAG.Cohomology.InvertibleDerived.exists_smul_bijective_of_iso_restrict`: a module that is
  invertible on $U$ is free of rank one near every point of $U$.
* `DCAG.Cohomology.InvertibleDerived.not_mem_of_degree_ne`: open subsets with different degrees are
  disjoint.

## References

* [Stacks Project, Tag 0FPG](https://stacks.math.columbia.edu/tag/0FPG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open StrictlyPerfect DCAG.SheafOfModules.DerivedMonoidal

universe u d

namespace DCAG.Cohomology.InvertibleDerived

variable {X : RingedSpace.{u, u}}

/-- The stalks of an open subspace of $X$ are local rings if those of $X$ are. -/
theorem isLocalRing_restrict_stalk (hloc : ∀ x : X.carrier, IsLocalRing (X.presheaf.stalk x))
    (U : Opens X.carrier) (y : (X.restrict U.isOpenEmbedding).carrier) :
    IsLocalRing ((X.restrict U.isOpenEmbedding).presheaf.stalk y) :=
  have : IsLocalRing (X.presheaf.stalk y.1) := hloc y.1
  (X.toPresheafedSpace.restrictStalkIso U.isOpenEmbedding y).symm.commRingCatIsoToRingEquiv
    |>.isLocalRing

/-- Bijectivity of $c \mapsto c\, s|_A$ on $\mathcal O_X(A)$ depends only on the open subset $A$. -/
theorem bijective_smul_res_congr (F : Mod X.sheaf) {W : Opens X.carrier}
    (s : F.val.obj (op W)) {A B : Opens X.carrier} (hAB : A = B) (hA : A ≤ W) (hB : B ≤ W)
    (h : Function.Bijective fun c : X.presheaf.obj (op A) ↦
      ringSec (U := op A) c • F.val.map (homOfLE hA).op s) :
    Function.Bijective fun c : X.presheaf.obj (op B) ↦
      ringSec (U := op B) c • F.val.map (homOfLE hB).op s := by
  subst hAB
  exact h

/-- The image in $X$ of the preimage in $U$ of an open subset $W \subseteq U$ is $W$. -/
private theorem functor_obj_preimage_eq {U W : Opens X.carrier} (hW : W ≤ U) :
    U.isOpenEmbedding.isOpenMap.functor.obj
      ⟨Subtype.val ⁻¹' (W : Set X.carrier), W.isOpen.preimage continuous_subtype_val⟩ = W := by
  ext z
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact hv
  · intro hz
    exact ⟨⟨z, hW hz⟩, hz, rfl⟩

/-- Let the stalks of $\mathcal O_X$ be local rings and $F|_U$ isomorphic to an invertible
$\mathcal O_U$-module. Every point of $U$ has a neighbourhood $W \subseteq U$ with a section
$s \in F(W)$ such that $\mathcal O_X(W') \to F(W')$, $c \mapsto c s$, is bijective for every open
$W' \subseteq W$. -/
theorem exists_smul_bijective_of_iso_restrict
    (hloc : ∀ x : X.carrier, IsLocalRing (X.presheaf.stalk x)) {U : Opens X.carrier}
    (F : Mod X.sheaf) {L : OXMod.{u, u} (X.restrict U.isOpenEmbedding)}
    (hL : IsInvertibleModule _ L) (φ : (X.restrictModules U).obj F ≅ L) {x : X.carrier}
    (hx : x ∈ U) :
    ∃ W : Opens X.carrier, x ∈ W ∧ W ≤ U ∧ ∃ s : F.val.obj (op W), ∀ (W' : Opens X.carrier)
      (h : W' ≤ W), Function.Bijective fun c : X.presheaf.obj (op W') ↦
        ringSec (U := op W') c • F.val.map (homOfLE h).op s := by
  let Y := X.restrict U.isOpenEmbedding
  have (y : Y.carrier) : IsLocalRing (Y.presheaf.stalk y) := isLocalRing_restrict_stalk hloc U y
  have : DCAG.SheafOfModules.IsInvertible Y.presheaf
      (_root_.structureSheafRing Y).property ((X.restrictModules U).obj F) :=
    have : DCAG.SheafOfModules.IsInvertible Y.presheaf
      (_root_.structureSheafRing Y).property L := hL
    DCAG.SheafOfModules.isInvertible_of_iso _ _ φ.symm
  obtain ⟨I, Xs, hcov, hiso⟩ :=
    (DCAG.SheafOfModules.Invertible.isLocallyTrivial_of_isInvertible
      ((X.restrictModules U).obj F)).exists_trivializing_cover
  obtain ⟨i, hi⟩ := ((Opens.coversTop_iff _ _).mp hcov).exists_mem (⟨x, hx⟩ : U)
  obtain ⟨e, he⟩ := DCAG.SheafOfModules.exists_smulSectionMap_bijective_of_over_iso_unit
    (hiso i).some
  refine ⟨U.isOpenEmbedding.isOpenMap.functor.obj (Xs i), ⟨⟨x, hx⟩, hi, rfl⟩,
    isOpenMap_functor_obj_le U (Xs i), e, fun W' hW' ↦ ?_⟩
  let V : Opens Y.carrier := ⟨Subtype.val ⁻¹' (W' : Set X.carrier),
    (W'.isOpen.preimage continuous_subtype_val)⟩
  have hVX : V ≤ Xs i := by
    intro v hv
    obtain ⟨w, hw, hwv⟩ := hW' hv
    exact (Subtype.ext hwv : w = v) ▸ hw
  have hVW : U.isOpenEmbedding.isOpenMap.functor.obj V = W' :=
    functor_obj_preimage_eq (hW'.trans (isOpenMap_functor_obj_le U (Xs i)))
  exact bijective_smul_res_congr F e hVW (U.isOpenEmbedding.isOpenMap.functor.monotone hVX) hW'
    (he (op (Over.mk (homOfLE hVX))))

/-- Two sections of an $\mathcal O_X$-module that agree on the members of a cover are equal. -/
theorem mod_eq_of_locally_eq (F : Mod X.sheaf) {ι : Type*} (U : ι → Opens X.carrier)
    (V : Opens X.carrier) (iUV : ∀ i, U i ⟶ V) (hcover : V ≤ iSup U) (m m' : F.val.obj (op V))
    (h : ∀ i, F.val.map (iUV i).op m = F.val.map (iUV i).op m') : m = m' :=
  TopCat.Sheaf.eq_of_locally_eq' (⟨F.val.presheaf, F.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat.{u} _)
    U V iUV hcover m m' h

/-- If $F|_U = 0$, then every section of $F$ over an open subset of $U$ is zero. -/
theorem eq_zero_of_isZero_restrict {U : Opens X.carrier} {F : Mod X.sheaf}
    (hF : IsZero ((X.restrictModules U).obj F)) {W : Opens X.carrier} (hW : W ≤ U)
    (m : F.val.obj (op W)) : m = 0 := by
  let V : Opens (X.restrict U.isOpenEmbedding).carrier :=
    ⟨Subtype.val ⁻¹' (W : Set X.carrier), W.isOpen.preimage continuous_subtype_val⟩
  have hVW : U.isOpenEmbedding.isOpenMap.functor.obj V = W := functor_obj_preimage_eq hW
  have key : ∀ m' : F.val.obj (op (U.isOpenEmbedding.isOpenMap.functor.obj V)), m' = 0 :=
    fun m' ↦ congrArg (fun f : (X.restrictModules U).obj F ⟶ (X.restrictModules U).obj F ↦
      (f.val.app (op V)).hom m') (hF.eq_of_src (𝟙 _) 0)
  clear_value V
  subst hVW
  exact key m

/-- If $F|_U = 0$, then $F(W)$ has one element for every open $W \subseteq U$. -/
private theorem subsingleton_obj_of_isZero_restrict {U : Opens X.carrier} {F : Mod X.sheaf}
    (hF : IsZero ((X.restrictModules U).obj F)) {W : Opens X.carrier} (hW : W ≤ U) :
    Subsingleton (F.val.obj (op W)) :=
  ⟨fun a b ↦ (eq_zero_of_isZero_restrict hF hW a).trans (eq_zero_of_isZero_restrict hF hW b).symm⟩

/-! ### The degrees are locally constant -/

/-- Let the stalks of $\mathcal O_X$ be local rings, $L[-n] \to E|_U$ and $L'[-n'] \to E|_{U'}$
quasi-isomorphisms with $L$ invertible and $n \neq n'$. Then $U$ and $U'$ are disjoint. -/
theorem not_mem_of_degree_ne (hloc : ∀ x : X.carrier, IsLocalRing (X.presheaf.stalk x))
    (E : CochainComplex (Mod X.sheaf) ℤ) {U U' : Opens X.carrier} {n n' : ℤ}
    {L : OXMod.{u, u} (X.restrict U.isOpenEmbedding)}
    {L' : OXMod.{u, u} (X.restrict U'.isOpenEmbedding)} (hL : IsInvertibleModule _ L)
    (f : (CochainComplex.singleFunctor _ n).obj L ⟶
      ((X.restrictModules U).mapHomologicalComplex (ComplexShape.up ℤ)).obj E) [QuasiIso f]
    (f' : (CochainComplex.singleFunctor _ n').obj L' ⟶
      ((X.restrictModules U').mapHomologicalComplex (ComplexShape.up ℤ)).obj E) [QuasiIso f']
    (hnn' : n ≠ n') {x : X.carrier} (hx : x ∈ U) : x ∉ U' := by
  intro hx'
  obtain ⟨φ⟩ := nonempty_restrictModules_homology_iso E f
  obtain ⟨W, hxW, -, s, hs⟩ := exists_smul_bijective_of_iso_restrict hloc _ hL φ hx
  have hz := isZero_restrictModules_homology_of_ne E f' hnn'
  have hsub : Subsingleton (X.presheaf.obj (op (W ⊓ U'))) :=
    ⟨fun _ _ ↦ (hs (W ⊓ U') inf_le_left).injective
      (@Subsingleton.elim _ (subsingleton_obj_of_isZero_restrict hz inf_le_right) _ _)⟩
  exact not_subsingleton_sections_of_isLocalRing_stalk x (hloc x)
    (Opens.mem_inf.mpr ⟨hxW, hx'⟩) hsub

/-! ### Global sections and covers -/

section Cover

variable {I : Type u} (U : I → Opens X.carrier) (hU : iSup U = ⊤)

include hU in
/-- Two global sections of $\mathcal O_X$ that agree on the members of a cover of $X$ are equal. -/
theorem global_eq_of_res_eq {s t : X.presheaf.obj (op ⊤)}
    (h : ∀ i, globalRes s (U i) = globalRes t (U i)) : s = t :=
  presheaf_eq_of_locally_eq U ⊤ (fun _ ↦ homOfLE le_top) (hU ▸ le_rfl) s t h

include hU in
/-- Every point of $X$ lies in a member of a cover of $X$. -/
theorem exists_mem_of_iSup_eq_top (x : X.carrier) : ∃ i, x ∈ U i :=
  Opens.mem_iSup.mp (hU ▸ (show x ∈ (⊤ : Opens X.carrier) from trivial))

/-- $(t m)|_V = t|_V m|_V$ for a global section $t$ of $\mathcal O_X$. -/
theorem res_smulHom (t : X.presheaf.obj (op ⊤)) (F : Mod X.sheaf) {W V : Opens X.carrier}
    (h : V ≤ W) (m : F.val.obj (op W)) :
    F.val.map (homOfLE h).op ((smulHom t F).val.app (op W) m) =
      ringSec (U := op V) (globalRes t V) • F.val.map (homOfLE h).op m :=
  (F.val.map_smul _ _ m).trans
    (congrArg (fun a : (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf).obj.obj (op V) ↦
      a • F.val.map (homOfLE h).op m) (map_globalRes t (homOfLE h).op))

end Cover

end DCAG.Cohomology.InvertibleDerived

end
