/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Intersection/TorFormula/CoherentTorSheaves.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkwiseIsomorphism
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.Noetherian.CoherentHomology
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedTensor
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DerivedTensorProduct
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import Preliminaries.SheavesOfModules.StalkKFlat
public import SchemeTheory.PropertiesOfSchemes.Regular
public import SchemeTheory.PropertiesOfSchemes.StalkSupport
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentComplex.PerfectBoundedCoherent
import Preliminaries.CohomologyOfSheaves.KFlat.StalkCriterion
import Preliminaries.MoreOnAlgebra.KFlat.AcyclicModule
import Preliminaries.Tags.StacksAttribute
import SchemeTheory.PropertiesOfSchemes.RegularCharacterization

/-!
# Coherence and support of the Tor sheaves

Let `X` be a locally Noetherian scheme. The Tor sheaves
`Tor_p^{𝒪_X}(ℱ, 𝒢) = H^{-p}(ℱ ⊗ᴸ_{𝒪_X} 𝒢)` of two coherent `𝒪_X`-modules are coherent, and
`D⁻_Coh(𝒪_X)` — the complexes which are bounded above and have coherent cohomology sheaves — is
closed under the derived tensor product.

On an arbitrary scheme every `Tor_p^{𝒪_X}(ℱ, 𝒢)` is supported on `Supp(ℱ) ∩ Supp(𝒢)`, and on a
regular — that is, nonsingular — scheme the Tor sheaves of two coherent modules are coherent,
regularity entering only through local Noetherianity. These are two of the four clauses of
[Stacks, Tag 0AZT]; the other two, that the stalk of `Tor_p^{𝒪_X}(ℱ, 𝒢)` at `x` is
`Tor_p^{𝒪_{X, x}}(ℱ_x, 𝒢_x)` and that the Tor sheaves vanish for `p > dim(X)`, are not proved
here.

Part (2) is proved first, from the identification of the pseudo-coherent objects of
`D_QCoh(𝒪_X)` with `D⁻_Coh(𝒪_X)` ([Stacks, Tag 08E8]) and the stability of pseudo-coherence
under the derived tensor product ([Stacks, Tag 09J3]); the quasi-coherence of the cohomology of
the derived tensor product, which the first of these needs as an input, is [Stacks, Tag 08DX].
Part (1) is part (2) applied to the two modules placed in degree `0`: such an object is bounded
above and its only nonzero cohomology sheaf is the module itself.

The support statement is proved stalkwise. Taking stalks at `x` is exact, so it commutes with
cohomology and carries a total tensor complex to the total tensor complex of the two complexes
of stalks ([Stacks, Tag 01CB] read at the level of complexes); writing `ℱ` and `𝒢` as the
classes of K-flat complexes `P` and `Q` therefore presents the stalk of `Tor_p^{𝒪_X}(ℱ, 𝒢)` at
`x` as `H^{-p}(Tot(P_x ⊗_{𝒪_{X, x}} Q_x))`. If the stalk of `ℱ` at `x` vanishes then `P_x` is
acyclic, and `Tot(P_x ⊗ Q_x)` is acyclic because `Q_x` is K-flat ([Stacks, Tag 06YB]); if the
stalk of `𝒢` vanishes the same argument runs with the two roles exchanged, K-flatness over a
commutative ring being a condition on either variable of the tensor product. This gives no
identification of the stalk with a Tor module over `𝒪_{X, x}`, which is why the stalk clause of
[Stacks, Tag 0AZT] is absent, and with it the degree bound that is deduced from it.

## Main definitions

* `AlgebraicGeometry.TorFormula.derivedTensor`: `⊗ᴸ_{𝒪_X}` on `D(𝒪_X)` for a scheme `X`.

## Main results

* `AlgebraicGeometry.TorFormula.derivedCategoryBMinus_derivedTensor`: part (2), `D⁻_Coh(𝒪_X)` is
  closed under the derived tensor product.
* `AlgebraicGeometry.TorFormula.supp_torSheaf_subset_inter`: the Tor sheaves are supported on
  the intersection of the supports of the two modules.

## Implementation notes

`D⁻_Coh(𝒪_X)` is `DerivedCategoryB.derivedCategoryBMinus` at the coherence property, that is,
the conjunction of `DerivedCategoryB.IsBoundedAbove` and coherence of every cohomology sheaf.

*Two models of `D(𝒪_X)`.* Pseudo-coherence on a ringed space is developed at the standard model
`CategoryTheory.HasDerivedCategory.standard`, which the statements of [Stacks, Tag 08E8] and
[Stacks, Tag 09J3] therefore mention, while [Stacks, Tag 08DX] is available only at the locally
small model `AlgebraicGeometry.Scheme.Modules.hasDerivedCategory`, because essential
surjectivity of derived sheafification is. The two are different types and no comparison functor
between them is used here. Instead the quasi-coherence statement is crossed at the level of
*complexes*, where there is no derived category to disagree about:
`isQuasicoherent_homology_totalTensorComplex` is a statement about the total tensor complex of
two K-flat complexes, proved at the locally small model, and
`isQuasicoherent_homology_derivedTensor` reads it back at the standard model through K-flat
representatives, the derived tensor product being the total tensor complex on those. Everything
after that lemma is at the standard model, which the local instance of raised priority selects
in preference to the locally small one.

## References

* [Stacks Project, Tag 0AZS](https://stacks.math.columbia.edu/tag/0AZS)
* [Stacks Project, Tag 0AZT](https://stacks.math.columbia.edu/tag/0AZT)
* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
* [Stacks Project, Tag 02IT](https://stacks.math.columbia.edu/tag/02IT)
* [Stacks Project, Tag 06YB](https://stacks.math.columbia.edu/tag/06YB)
* [Stacks Project, Tag 08DX](https://stacks.math.columbia.edu/tag/08DX)
* [Stacks Project, Tag 08E8](https://stacks.math.columbia.edu/tag/08E8)
* [Stacks Project, Tag 09J3](https://stacks.math.columbia.edu/tag/09J3)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for `R`-modules.
-- `D(R)` for sheaves of modules on a small site.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.TorFormula

/-! ### Quasi-coherence of the cohomology of a total tensor complex -/

/-- The cohomology of a complex is quasi-coherent iff that of its class in `D(𝒪_X)` is. -/
private theorem isQuasicoherent_homology_Q_obj_iff.{w} (X : Scheme.{u})
    [HasDerivedCategory.{w} X.Modules]
    (A : DCAG.Duality.TensorComplex X) (j : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules j).obj (DerivedCategory.Q.obj A)).IsQuasicoherent ↔
      (A.homology j).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_iff_of_iso
    ((DerivedCategory.homologyFunctorFactors X.Modules j).app A)

/-- **The cohomology sheaves of the total tensor complex of two K-flat complexes with
quasi-coherent cohomology are quasi-coherent.** This is [Stacks, Tag 08DX] part (1) read at the
level of complexes: `Tot(P ⊗_{𝒪_X} Q)` represents the derived tensor product of the classes of
`P` and of `Q`, and the cohomology of the class of a complex is the cohomology of the complex. -/
theorem isQuasicoherent_homology_totalTensorComplex (X : Scheme.{u})
    (P Q : DCAG.Duality.TensorComplex X)
    (hP : DCAG.SheafOfModules.KFlat.{u, u, u} X.sheaf P)
    (hQ : DCAG.SheafOfModules.KFlat.{u, u, u} X.sheaf Q)
    (hPq : ∀ j : ℤ, (P.homology j).IsQuasicoherent)
    (hQq : ∀ j : ℤ, (Q.homology j).IsQuasicoherent)
    (i : ℤ) :
    ((DCAG.Duality.totalTensorComplex P Q).homology i).IsQuasicoherent := by
  have h1 : ((DerivedCategory.homologyFunctor X.Modules i).obj
      (DerivedCategory.Q.obj (DCAG.Duality.totalTensorComplex P Q))).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      ((DerivedCategory.homologyFunctor X.Modules i).mapIso
        ((DCAG.Cohomology.TorAmplitude.derTensor X.toRingedSpace).comparison P Q hP hQ))
      (DCAG.Duality.isQuasicoherent_homology_derivedTensor X
        ⟨DerivedCategory.Q.obj P, fun j => (isQuasicoherent_homology_Q_obj_iff X P j).2 (hPq j)⟩
        ⟨DerivedCategory.Q.obj Q, fun j => (isQuasicoherent_homology_Q_obj_iff X Q j).2 (hQq j)⟩
        i)
  exact (isQuasicoherent_homology_Q_obj_iff X _ i).1 h1

section

-- The priority selects the standard model of `D(𝒪_X)`, which pseudo-coherence is developed at,
-- over the locally small one supplied by `AlgebraicGeometry.Scheme.Modules.hasDerivedCategory`.
attribute [local instance 100000] HasDerivedCategory.standard

/-! ### The derived tensor product and the Tor sheaves -/

/-- **`⊗ᴸ_{𝒪_X}`, the derived tensor product on `D(𝒪_X)` for a scheme `X`.** A scheme is a ringed
space and a ringed space is the ringed site of its opens, so this is the derived tensor product
of [Stacks, Tag 06YH]. -/
abbrev derivedTensor (X : Scheme.{u}) :
    DerivedCategory X.Modules ⥤ DerivedCategory X.Modules ⥤ DerivedCategory X.Modules :=
  (DCAG.Cohomology.TorAmplitude.derTensor X.toRingedSpace).tensor

/-! ### Quasi-coherence of the cohomology of the derived tensor product -/

/-- **Every object of `D(𝒪_X)` is the class of a K-flat complex**, by the existence of K-flat
resolutions ([Stacks, Tag 06YS]) and the invertibility of a quasi-isomorphism in the derived
category. -/
theorem exists_kFlatComplex_iso (X : Scheme.{u}) (E : DerivedCategory X.Modules) :
    ∃ P : DCAG.Duality.TensorComplex X, DCAG.SheafOfModules.KFlat.{u, u, u} X.sheaf P ∧
      Nonempty ((DerivedCategory.Q.obj P : DerivedCategory X.Modules) ≅ E) := by
  obtain ⟨P, p, hP, hp⟩ := DCAG.DerivedTensor.RingedSite.exists_kFlat_quasiIso X.sheaf
    (DerivedCategory.Q.objPreimage E)
  have hiso := (DerivedCategory.isIso_Q_map_iff_quasiIso
    (C := DCAG.DerivedTensor.RingedSite.Modules X.sheaf) p).2 hp
  exact ⟨P, hP, ⟨@asIso _ _ _ _ (DerivedCategory.Q.map p) hiso ≪≫
    DerivedCategory.Q.objObjPreimageIso E⟩⟩

/-- **[Stacks, Tag 08DX] part (1): the cohomology sheaves of `K ⊗ᴸ_{𝒪_X} L` are quasi-coherent
as soon as those of `K` and of `L` are.** Each factor is replaced by a K-flat representative, on
which the derived tensor product is the total tensor complex. -/
theorem isQuasicoherent_homology_derivedTensor (X : Scheme.{u})
    (K L : DerivedCategory X.Modules)
    (hK : ∀ j : ℤ, ((DerivedCategory.homologyFunctor X.Modules j).obj K).IsQuasicoherent)
    (hL : ∀ j : ℤ, ((DerivedCategory.homologyFunctor X.Modules j).obj L).IsQuasicoherent)
    (i : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules i).obj
      (((derivedTensor X).obj K).obj L)).IsQuasicoherent := by
  obtain ⟨A, hA, ⟨eA⟩⟩ := exists_kFlatComplex_iso X K
  obtain ⟨B, hB, ⟨eB⟩⟩ := exists_kFlatComplex_iso X L
  have hAq : ∀ j : ℤ, (A.homology j).IsQuasicoherent := fun j =>
    (isQuasicoherent_homology_Q_obj_iff X A j).1
      ((SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
        ((DerivedCategory.homologyFunctor X.Modules j).mapIso eA).symm (hK j))
  have hBq : ∀ j : ℤ, (B.homology j).IsQuasicoherent := fun j =>
    (isQuasicoherent_homology_Q_obj_iff X B j).1
      ((SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
        ((DerivedCategory.homologyFunctor X.Modules j).mapIso eB).symm (hL j))
  have eG : (DerivedCategory.Q.obj (DCAG.Duality.totalTensorComplex A B) :
      DerivedCategory X.Modules) ≅ ((derivedTensor X).obj K).obj L :=
    ((DCAG.Cohomology.TorAmplitude.derTensor X.toRingedSpace).comparison A B hA hB).symm ≪≫
      ((derivedTensor X).mapIso eA).app _ ≪≫ ((derivedTensor X).obj K).mapIso eB
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    ((DerivedCategory.homologyFunctor X.Modules i).mapIso eG)
    ((isQuasicoherent_homology_Q_obj_iff X _ i).2
      (isQuasicoherent_homology_totalTensorComplex X A B hA hB hAq hBq i))

/-! ### `D⁻_Coh(𝒪_X)` is closed under the derived tensor product -/

/-- **An object of `D⁻_Coh(𝒪_X)` is pseudo-coherent.** This is the easy half of
[Stacks, Tag 08E8] at a locally Noetherian scheme: a coherent module placed in a single degree
is pseudo-coherent in every degree, and an object bounded above whose cohomology sheaves are
pseudo-coherent in the shifted degrees is pseudo-coherent. -/
theorem isPseudoCoherent_of_isBoundedAbove_of_isCoherent_homology (X : Scheme.{u})
    [IsLocallyNoetherian X] (E : DerivedCategory X.Modules)
    (hb : DerivedCategoryB.IsBoundedAbove E)
    (hc : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj E).IsCoherent) :
    RingedSpace.IsPseudoCoherent (X := X.toRingedSpace) E := by
  obtain ⟨b, hbz⟩ := hb
  have hfrom : ∀ m : ℤ, RingedSpace.IsPseudoCoherentFrom (X := X.toRingedSpace) E m := fun m =>
    RingedSpace.isPseudoCoherentFrom_of_isLE_homology E m b
      ((DerivedCategory.isLE_iff E b).mpr fun j hj => hbz j hj)
      fun i _ => isPseudoCoherentFrom_singleFunctor_zero_of_isCoherent X _
        (hc i).stacksIsCoherent (m - i)
  obtain ⟨K, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
    (F := DerivedCategory.Q (C := StrictlyPerfect.OXMod.{u, u} X.toRingedSpace)) E
  exact ⟨K, fun m => RingedSpace.isPseudoCoherentComplexFrom_of_iso E m (hfrom m) K e, ⟨e⟩⟩

/-- **[Stacks, Tag 0AZS] part (2).** Let `X` be a locally Noetherian scheme. If `K` and `L` are
in `D⁻_Coh(𝒪_X)` then so is `K ⊗ᴸ_{𝒪_X} L`.

Being in `D⁻_Coh(𝒪_X)` is equivalent to being pseudo-coherent ([Stacks, Tag 08E8]), and the
derived tensor product of two pseudo-coherent objects is pseudo-coherent
([Stacks, Tag 09J3]). Reading the equivalence backwards needs the cohomology sheaves of the
derived tensor product to be quasi-coherent, which is [Stacks, Tag 08DX]; the bound above is
`a + b` for bounds `a` and `b` of the two factors. -/
@[stacks 0AZS "part (2): D⁻_Coh is closed under the derived tensor product",
  sga "6 I 2.16.1" "b), special case"]
theorem derivedCategoryBMinus_derivedTensor (X : Scheme.{u}) [IsLocallyNoetherian X]
    (K L : DerivedCategory X.Modules)
    (hK : DerivedCategoryB.derivedCategoryBMinus (fun F : X.Modules => F.IsCoherent) K)
    (hL : DerivedCategoryB.derivedCategoryBMinus (fun F : X.Modules => F.IsCoherent) L) :
    DerivedCategoryB.derivedCategoryBMinus (fun F : X.Modules => F.IsCoherent)
      (((derivedTensor X).obj K).obj L) := by
  obtain ⟨hKb, hKc⟩ := hK
  obtain ⟨hLb, hLc⟩ := hL
  have hKq : ∀ j : ℤ, ((DerivedCategory.homologyFunctor X.Modules j).obj K).IsQuasicoherent :=
    fun j => have := hKc j; _root_.isQuasicoherent_of_isCoherent _
  have hLq : ∀ j : ℤ, ((DerivedCategory.homologyFunctor X.Modules j).obj L).IsQuasicoherent :=
    fun j => have := hLc j; _root_.isQuasicoherent_of_isCoherent _
  have hpc := RingedSpace.isPseudoCoherent_derivedTensorProduct X.toRingedSpace
    (DCAG.Cohomology.TorAmplitude.derTensor X.toRingedSpace) K L
    (isPseudoCoherent_of_isBoundedAbove_of_isCoherent_homology X K hKb hKc)
    (isPseudoCoherent_of_isBoundedAbove_of_isCoherent_homology X L hLb hLc)
  obtain ⟨a, ha⟩ := hKb
  obtain ⟨b, hb⟩ := hLb
  have hKLE : K.IsLE a := (DerivedCategory.isLE_iff K a).mpr fun j hj => ha j hj
  have hLLE : L.IsLE b := (DerivedCategory.isLE_iff L b).mpr fun j hj => hb j hj
  have : (((derivedTensor X).obj K).obj L).IsLE (a + b) :=
    @DCAG.DerivedTensor.RingedSite.isLE_derivedTensorProduct _ _ _ X.sheaf _ _ _ _ _ _ _
      K L a b hKLE hLLE
  exact ⟨⟨a + b, fun n hn => DerivedCategory.isZero_of_isLE _ (a + b) n hn⟩, fun i =>
    isCoherent_homology_of_isPseudoCoherentFrom X (((derivedTensor X).obj K).obj L) i
      (isQuasicoherent_homology_derivedTensor X K L hKq hLq)
      (hpc.isPseudoCoherentFrom i) i le_rfl⟩

/-! ### Coherence of the Tor sheaves -/

/-- **A module placed in degree `0` is bounded above**, with bound `0`. -/
theorem isBoundedAbove_singleFunctor_obj (X : Scheme.{u}) (F : X.Modules) :
    DerivedCategoryB.IsBoundedAbove ((DerivedCategory.singleFunctor X.Modules 0).obj F) :=
  ⟨0, fun n hn => DerivedCategory.isZero_of_isLE _ 0 n hn⟩

/-- The cohomology sheaves of a module placed in degree `0` vanish away from degree `0`. -/
private theorem isZero_homology_singleFunctor_obj (X : Scheme.{u}) (F : X.Modules) {i : ℤ}
    (hi : i ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj
      ((DerivedCategory.singleFunctor X.Modules 0).obj F)) := by
  rcases hi.lt_or_gt with hi | hi
  exacts [DerivedCategory.isZero_of_isGE _ 0 i hi, DerivedCategory.isZero_of_isLE _ 0 i hi]

/-- **The cohomology sheaves of a coherent module placed in degree `0` are coherent**: the one in
degree `0` is the module itself, and the others vanish. -/
theorem isCoherent_homology_singleFunctor_obj (X : Scheme.{u}) (F : X.Modules)
    (hF : F.IsCoherent) (i : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules i).obj
      ((DerivedCategory.singleFunctor X.Modules 0).obj F)).IsCoherent := by
  by_cases hi : i = 0
  · subst hi
    exact (DCAG.AlgebraicGeometry.PerfectCohomology.isCoherentStacks_of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso X.Modules 0).app F).symm
      hF.stacksIsCoherent).rootIsCoherent
  · exact (DCAG.SheafOfModules.isCoherent_of_isZero
      (isZero_homology_singleFunctor_obj X F hi)).rootIsCoherent

end

end AlgebraicGeometry.TorFormula

end
