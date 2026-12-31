/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InvertibleDerivedConnected.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.InvertibleDerived.Objects
import Preliminaries.CohomologyOfSheaves.InvertibleDerived.ClauseOneToTwo
import Preliminaries.CohomologyOfSheaves.InvertibleDerived.ClauseThree
import Preliminaries.CohomologyOfSheaves.InvertibleDerived.LocalGenerators
import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictZero
import Preliminaries.DerivedCategories.SingleDegree
import Preliminaries.SheavesOfModules.Divisors.IdealSheafSections.DualBasisOne

/-!
# Invertible objects of the derived category of a connected ringed space

Let $(X, \mathcal O_X)$ be a connected ringed space whose stalks are local rings.  An invertible
object of $D(\mathcal O_X)$ is locally a shift of an invertible module.  The degree of the shift is
locally constant, hence constant.

## Main results

* `DCAG.Cohomology.InvertibleDerived.exists_isInvertibleModule_iso_singleFunctor`: an invertible
  object of $D(\mathcal O_X)$ is isomorphic to $\mathcal L[-m]$ for an integer $m$ and an invertible
  $\mathcal O_X$-module $\mathcal L$.

## References

* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K)
* [Stacks Project, Tag 0FPG](https://stacks.math.columbia.edu/tag/0FPG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open StrictlyPerfect DCAG.SheafOfModules.DerivedMonoidal

universe u d

namespace DCAG.Cohomology.InvertibleDerived

variable {X : RingedSpace.{u, u}}

/-- Let $(U_i)$ be an open covering of a connected space and $(n_i)$ integers such that
$U_i \cap U_j = \emptyset$ whenever $n_i \neq n_j$. Then the $n_i$ with $U_i \neq \emptyset$ are
equal. -/
theorem exists_deg_eq_of_connected [ConnectedSpace X.carrier] {I : Type*}
    (U : I → Opens X.carrier) (hU : ∀ x : X.carrier, ∃ i, x ∈ U i) (deg : I → ℤ)
    (hdisj : ∀ i j, deg i ≠ deg j → ∀ x, x ∈ U i → x ∉ U j) :
    ∃ m : ℤ, ∀ (i : I) (x : X.carrier), x ∈ U i → deg i = m := by
  choose ι hι using hU
  have hd {i : I} {x : X.carrier} (hx : x ∈ U i) : deg (ι x) = deg i :=
    by_contra fun h ↦ hdisj _ _ h x (hι x) hx
  have hloc : IsLocallyConstant fun x ↦ deg (ι x) := (IsLocallyConstant.iff_exists_open _).2
    fun x ↦ ⟨U (ι x), (U (ι x)).isOpen, hι x, fun y hy ↦ hd hy⟩
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X.carrier)
  exact ⟨deg (ι x₀), fun i x hx ↦
    (hd hx).symm.trans (hloc.apply_eq_of_preconnectedSpace x x₀)⟩

/-- A complex $E$ with $H^k(E) = 0$ for $k \neq m$ is isomorphic to $H^m(E)[-m]$ in the derived
category. -/
private theorem nonempty_Q_obj_iso_singleFunctor_homology {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] (E : CochainComplex C ℤ) (m : ℤ)
    (hz : ∀ k, k ≠ m →
      IsZero ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) k).obj E)) :
    Nonempty (DerivedCategory.Q.obj E ≅ (DerivedCategory.singleFunctor C m).obj
      ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) m).obj E)) := by
  have hQ : ∀ k, k ≠ m → IsZero ((DerivedCategory.homologyFunctor C k).obj
      (DerivedCategory.Q.obj E)) := fun k hk ↦
    (hz k hk).of_iso ((DerivedCategory.homologyFunctorFactors C k).app E)
  have : (DerivedCategory.Q.obj E).IsGE m :=
    (DerivedCategory.isGE_iff _ m).mpr fun k hk ↦ hQ k hk.ne
  have : (DerivedCategory.Q.obj E).IsLE m :=
    (DerivedCategory.isLE_iff _ m).mpr fun k hk ↦ hQ k hk.ne'
  exact ⟨DerivedCategory.isoSingleFunctorHomology _ m ≪≫
    (DerivedCategory.singleFunctor C m).mapIso
      ((DerivedCategory.homologyFunctorFactors C m).app E)⟩

/-- If the stalks of $\mathcal O_X$ are local rings, then a module which is isomorphic to an
invertible module near every point is invertible. -/
private theorem isInvertibleModule_of_forall_iso_restrict
    (hloc : ∀ x : X.carrier, IsLocalRing (X.presheaf.stalk x)) (F : Mod X.sheaf)
    (U : X.carrier → Opens X.carrier) (hU : ∀ x, x ∈ U x)
    (L : ∀ x, Mod (X.restrict (U x).isOpenEmbedding).sheaf)
    (hL : ∀ x, DCAG.SheafOfModules.Tensor.IsInvertibleModule _ (L x))
    (φ : ∀ x, Nonempty ((X.restrictModules (U x)).obj F ≅ L x)) :
    DCAG.SheafOfModules.Tensor.IsInvertibleModule X.sheaf F := by
  have key : ∀ x : X.carrier, ∃ W : Opens X.carrier, x ∈ W ∧ ∃ s : F.val.obj (op W),
      ∀ (W' : Opens X.carrier) (h : W' ≤ W), Function.Bijective fun c : X.presheaf.obj (op W') ↦
        ringSec (U := op W') c • F.val.map (homOfLE h).op s := fun x ↦ by
    obtain ⟨W, hxW, -, s, hs⟩ :=
      exists_smul_bijective_of_iso_restrict hloc _ (hL x) (φ x).some (hU x)
    exact ⟨W, hxW, s, hs⟩
  choose W hxW s hs using key
  have hcovW : (Opens.grothendieckTopology X.carrier).CoversTop W :=
    (Opens.coversTop_iff _ _).mpr (IsOpenCover.mk (top_le_iff.mp fun x _ ↦
      Opens.mem_iSup.mpr ⟨x, hxW x⟩))
  exact DCAG.SheafOfModules.isInvertible_of_dualBasisOne _ _ hcovW fun x ↦
    DCAG.SheafOfModules.DualBasisOne.ofSmulBijective (W x) (s x) fun V ↦
      hs x V.unop.left (leOfHom V.unop.hom)

/-- Let $X$ be a connected ringed space whose stalks are local rings and $M$ an invertible object of
$D(\mathcal O_X)$. Then $M \cong \mathcal L[-m]$ for an integer $m$ and an invertible
$\mathcal O_X$-module $\mathcal L$. -/
theorem exists_isInvertibleModule_iso_singleFunctor [ConnectedSpace X.carrier]
    (hloc : ∀ x : X.carrier, IsLocalRing (X.presheaf.stalk x))
    [HasDerivedCategory.{d} (Mod X.sheaf)] (M : DerivedModules X.sheaf)
    (hM : IsInvertibleObject M) :
    ∃ (m : ℤ) (ℒ : Mod X.sheaf), DCAG.SheafOfModules.Tensor.IsInvertibleModule X.sheaf ℒ ∧
      Nonempty (M ≅ (DerivedCategory.singleFunctor (Mod X.sheaf) m).obj ℒ) := by
  classical
  obtain ⟨E, ⟨I, U, hU, hdata⟩, ⟨eM⟩⟩ :=
    hasLocalInvertibleDegree_of_hasInvertibleModuleDecomposition M
      (hasInvertibleModuleDecomposition_of_isInvertibleObject X M hM) hloc
  choose deg L hL f hf using hdata
  have hdisj : ∀ i j, deg i ≠ deg j → ∀ x, x ∈ U i → x ∉ U j := fun i j hij x hx ↦
    @not_mem_of_degree_ne X hloc E (U i) (U j) (deg i) (deg j) (L i) (L j) (hL i) (f i) (hf i)
      (f j) (hf j) hij x hx
  have hcov : ∀ x : X.carrier, ∃ i, x ∈ U i := exists_mem_of_iSup_eq_top U hU
  obtain ⟨m, hm⟩ := exists_deg_eq_of_connected U hcov deg hdisj
  choose ι hι using hcov
  have hz : ∀ k, k ≠ m →
      IsZero ((HomologicalComplex.homologyFunctor (Mod X.sheaf) (ComplexShape.up ℤ) k).obj E) :=
    fun k hk ↦ RingedSpace.isZero_of_restrictModules X _ (fun x ↦ U (ι x))
      (fun x ↦ ⟨x, hι x⟩) fun x ↦
        have := hf (ι x)
        isZero_restrictModules_homology_of_ne E (f (ι x)) (by rwa [hm (ι x) x (hι x)])
  have hinv := isInvertibleModule_of_forall_iso_restrict hloc
    ((HomologicalComplex.homologyFunctor (Mod X.sheaf) (ComplexShape.up ℤ) m).obj E)
    (fun x ↦ U (ι x)) hι (fun x ↦ L (ι x)) (fun x ↦ hL (ι x)) fun x ↦
      have := hf (ι x)
      hm (ι x) x (hι x) ▸ nonempty_restrictModules_homology_iso E (f (ι x))
  obtain ⟨e⟩ := nonempty_Q_obj_iso_singleFunctor_homology E m hz
  exact ⟨m, _, hinv, ⟨eM.symm ≪≫ e⟩⟩

end DCAG.Cohomology.InvertibleDerived

end
