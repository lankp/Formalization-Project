/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QcohInduction/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.FlasqueModulesAreAcyclic
public import Preliminaries.CohomologyOfSheaves.CechAndResolutions.KInjectiveRestriction
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.RestrictionOfKInjectives
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.DerivedSectionsOfAPushforward
public import Preliminaries.CohomologyOfSheaves.MayerVietorisHgroup.Basic
public import Preliminaries.CohomologyOfSheaves.RelativeMayerVietoris.LongExactSequence
public import Preliminaries.HomologicalAlgebra.Preadditive.Injective.Adjunction
public import Preliminaries.Injectives.KInjective.RightDerivedCriterion
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import Preliminaries.SheavesOnSpaces.PullbackPseudofunctor.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Quasicoherent
public import Preliminaries.ModulesOnSites.Sheaf.EvaluationConservative
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImageQcoh.LocalityAndExactness
public import SchemeTheory.Schemes.RelativeMayerVietoris.Qcoh

/-!
# Quasi-coherence of higher direct images

Let `f : X ⟶ S` be a quasi-compact and quasi-separated morphism of schemes and `F` a quasi-coherent
module on `X`.  Then `Rᵖ f_* F` is quasi-coherent for every `p`.

## Main definitions

* `DCAG.AlgebraicGeometry.QuasicoherentPushforwardInduction.QcohImage`: the statement for the
  restrictions of `f` and `F` to an open of `X`.

## Main results

* `DCAG.AlgebraicGeometry.HigherDirectImageQcoh.isQuasicoherent_higherDirectImage`: the statement
  above.
* `QuasicoherentPushforwardInduction.isQuasicoherent_rightDerivedPlus_of_isAffine`: the case of an
  affine base.
* `DCAG.AlgebraicGeometry.QuasicoherentPushforwardInduction.isQuasicoherent_of_mvSequence`: a term
  of the Mayer–Vietoris sequence is quasi-coherent if its four neighbours are.

## References

* [Stacks Project, Tag 01XJ](https://stacks.math.columbia.edu/tag/01XJ)
* [Stacks Project, Tag 01EC](https://stacks.math.columbia.edu/tag/01EC)
* [Stacks Project, Tag 08DR](https://stacks.math.columbia.edu/tag/08DR)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry RingedSpaceModuleAdjunction
open DCAG.Cohomology.RelativeMayerVietoris

universe u

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.AlgebraicGeometry.QuasicoherentPushforwardInduction

variable {X S : Scheme.{u}}

section Biprod

attribute [local instance 2000] CategoryTheory.Abelian.hasBinaryBiproducts
attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

/-- Let `G` and `H` be functors with values in the modules on `S`.  If `G M` and `H M` are
quasi-coherent, then so is `(G ⊞ H) M`. -/
theorem isQuasicoherent_biprod_obj {Y : Scheme.{u}}
    (F G : SheafOfModules.{u} Y.ringCatSheaf ⥤ SheafOfModules.{u} S.ringCatSheaf)
    (M : SheafOfModules.{u} Y.ringCatSheaf)
    (hF : (F.obj M).IsQuasicoherent) (hG : (G.obj M).IsQuasicoherent) :
    ((F ⊞ G).obj M).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent S.ringCatSheaf).prop_of_iso
    (((evaluation (SheafOfModules.{u} Y.ringCatSheaf)
      (SheafOfModules.{u} S.ringCatSheaf)).obj M).mapBiprod F G).symm
    (RelativeMayerVietoris.isQuasicoherent_biprod _ _ hF hG)

end Biprod

/-! ### Reading the higher direct image off the Mayer-Vietoris sequence -/

section Sequence

attribute [local instance 2000] CategoryTheory.Abelian.hasBinaryBiproducts

/-- A term of the Mayer–Vietoris sequence of a covering by two opens is quasi-coherent if its four
neighbours are. -/
theorem isQuasicoherent_of_mvSequence {Z U V W : RingedSpace.{u, u}}
    {g : Z ⟶ S.toRingedSpace} {iU : U ⟶ Z} {iV : V ⟶ Z} {iW : W ⟶ Z}
    (MV : RelativeMayerVietorisSequencePlus g iU iV iW)
    (M : SheafOfModules.{u} (structureSheafRing Z)) (m : ℤ)
    (hC : ((restrictedHigherDirectImagePlus g iU m ⊞
      restrictedHigherDirectImagePlus g iV m).obj M).IsQuasicoherent)
    (hI : ((restrictedHigherDirectImagePlus g iW m).obj M).IsQuasicoherent)
    (hC' : ((restrictedHigherDirectImagePlus g iU (m + 1) ⊞
      restrictedHigherDirectImagePlus g iV (m + 1)).obj M).IsQuasicoherent)
    (hI' : ((restrictedHigherDirectImagePlus g iW (m + 1)).obj M).IsQuasicoherent) :
    ((higherDirectImagePlus g (m + 1)).obj M).IsQuasicoherent := by
  obtain ⟨zab, eab⟩ := MV.exact_intersection m M
  obtain ⟨zbc, ebc⟩ := MV.exact_base m M
  obtain ⟨zcd, ecd⟩ := MV.exact_cover (m + 1) M
  exact HigherDirectImageQcoh.isQuasicoherent_of_exact₄ _ _ _ _ zab zbc zcd eab ebc ecd
    hC hI hC' hI'

end Sequence

/-- If the higher direct image of `(i ≫ j)^* F` along `(i ≫ j) ≫ f` is quasi-coherent, then so is
that of `i^* j^* F` along `i ≫ (j ≫ f)`. -/
theorem isQuasicoherent_nested {Y Z : Scheme.{u}} (f : X ⟶ S) (j : Y ⟶ X) (i : Z ⟶ Y)
    (F : X.Modules) (n : ℤ)
    (h : (((Scheme.Modules.pushforward ((i ≫ j) ≫ f)).rightDerivedPlus n).obj
      ((Scheme.Modules.pullback (i ≫ j)).obj F)).IsQuasicoherent) :
    (((Scheme.Modules.pushforward (i ≫ j ≫ f)).rightDerivedPlus n).obj
      ((Scheme.Modules.pullback i).obj ((Scheme.Modules.pullback j).obj F))).IsQuasicoherent := by
  simp only [Category.assoc] at h
  exact (SheafOfModules.isQuasicoherent S.ringCatSheaf).prop_of_iso
    (((Scheme.Modules.pushforward (i ≫ j ≫ f)).rightDerivedPlus n).mapIso
      ((Scheme.Modules.pullbackComp i j).app F).symm) h

section Step

attribute [local instance 2000] CategoryTheory.Abelian.hasBinaryBiproducts

/-- Let `A` and `B` be opens which cover `Y`.  If the higher direct images of the restrictions of
`j^* F` to `A`, `B` and `A ⊓ B` are quasi-coherent in all degrees, then so is `Rᵐ⁺¹ (j ≫ f)_* (j^*
F)`. -/
theorem isQuasicoherent_succ_of_cover (f : X ⟶ S) (F : X.Modules) {Y : Scheme.{u}} (j : Y ⟶ X)
    (A B : Y.Opens) (hcover : A ⊔ B = ⊤) (m : ℤ)
    (hA : ∀ k : ℤ, (((Scheme.Modules.pushforward (A.ι ≫ j ≫ f)).rightDerivedPlus k).obj
      ((Scheme.Modules.pullback A.ι).obj ((Scheme.Modules.pullback j).obj F))).IsQuasicoherent)
    (hB : ∀ k : ℤ, (((Scheme.Modules.pushforward (B.ι ≫ j ≫ f)).rightDerivedPlus k).obj
      ((Scheme.Modules.pullback B.ι).obj ((Scheme.Modules.pullback j).obj F))).IsQuasicoherent)
    (hI : ∀ k : ℤ, (((Scheme.Modules.pushforward ((A ⊓ B).ι ≫ j ≫ f)).rightDerivedPlus k).obj
      ((Scheme.Modules.pullback (A ⊓ B).ι).obj
        ((Scheme.Modules.pullback j).obj F))).IsQuasicoherent) :
    (((Scheme.Modules.pushforward (j ≫ f)).rightDerivedPlus (m + 1)).obj
      ((Scheme.Modules.pullback j).obj F)).IsQuasicoherent := by
  have hcov : Set.range (A.ι.toLRSHom.toShHom).hom.base ∪
      Set.range (B.ι.toLRSHom.toShHom).hom.base = Set.univ := by
    change Set.range A.ι.base ∪ Set.range B.ι.base = Set.univ
    rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    exact congrArg (fun T : Y.Opens => (T : Set Y)) hcover
  have hint : Set.range ((A ⊓ B).ι.toLRSHom.toShHom).hom.base =
      Set.range (A.ι.toLRSHom.toShHom).hom.base ∩
        Set.range (B.ι.toLRSHom.toShHom).hom.base := by
    change Set.range (A ⊓ B).ι.base = Set.range A.ι.base ∩ Set.range B.ι.base
    rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι, Scheme.Opens.range_ι, Opens.coe_inf]
  obtain ⟨MV⟩ := relativeMayerVietorisPlus (j ≫ f).toLRSHom.toShHom
    A.ι.toLRSHom.toShHom B.ι.toLRSHom.toShHom (A ⊓ B).ι.toLRSHom.toShHom hcov hint
  exact isQuasicoherent_of_mvSequence MV ((Scheme.Modules.pullback j).obj F) m
    (isQuasicoherent_biprod_obj _ _ _ (hA m) (hB m)) (hI m)
    (isQuasicoherent_biprod_obj _ _ _ (hA (m + 1)) (hB (m + 1))) (hI (m + 1))

end Step

/-! ### The induction predicate -/

/-- The property of an open `U` of `X` that, for every open immersion `j` with image `U`, the higher
direct images of `j^* F` along `j ≫ f` are quasi-coherent. -/
def QcohImage (f : X ⟶ S) (F : X.Modules) (U : X.Opens) : Prop :=
  ∀ ⦃Y : Scheme.{u}⦄ (j : Y ⟶ X), IsOpenImmersion j → Set.range j.base = U → ∀ n : ℤ,
    (((Scheme.Modules.pushforward (j ≫ f)).rightDerivedPlus n).obj
      ((Scheme.Modules.pullback j).obj F)).IsQuasicoherent

/-- Let `j` be an open immersion and `U` an open contained in its image.  The image of the inclusion
of `j ⁻¹ᵁ U` followed by `j` is `U`. -/
theorem range_preimage_ι_comp {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (W U : X.Opens)
    (hW : j.opensRange = W) (hUW : U ≤ W) : Set.range ((j ⁻¹ᵁ U).ι ≫ j).base = U := by
  change (((j ⁻¹ᵁ U).ι ≫ j).opensRange : Set X) = U
  rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι,
    Scheme.Hom.image_preimage_eq_opensRange_inf, hW]
  exact inf_eq_right.mpr hUW

/-- If `U`, `V` and `U ⊓ V` have the property `QcohImage f F`, then so does `U ⊔ V`. -/
theorem qcohImage_sup (f : X ⟶ S) (F : X.Modules) (U V : X.Opens)
    (hU : QcohImage f F U) (hV : QcohImage f F V) (hI : QcohImage f F (U ⊓ V)) :
    QcohImage f F (U ⊔ V) := by
  intro Y j _ hrange n
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, n = m + 1 := ⟨n - 1, by lia⟩
  have hRange : j.opensRange = U ⊔ V := SetLike.coe_injective hrange
  have hAB : j ⁻¹ᵁ U ⊔ j ⁻¹ᵁ V = ⊤ := by
    ext y
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    have hy : j.base y ∈ ((U ⊔ V : X.Opens) : Set X) := hrange ▸ ⟨y, rfl⟩
    simpa using hy
  refine isQuasicoherent_succ_of_cover f F j (j ⁻¹ᵁ U) (j ⁻¹ᵁ V) hAB m
    (fun k => isQuasicoherent_nested f j (j ⁻¹ᵁ U).ι F k
      (hU _ inferInstance (range_preimage_ι_comp j (U ⊔ V) U hRange le_sup_left) k))
    (fun k => isQuasicoherent_nested f j (j ⁻¹ᵁ V).ι F k
      (hV _ inferInstance (range_preimage_ι_comp j (U ⊔ V) V hRange le_sup_right) k)) ?_
  intro k
  rw [← Scheme.Hom.preimage_inf]
  exact isQuasicoherent_nested f j (j ⁻¹ᵁ (U ⊓ V)).ι F k
    (hI _ inferInstance
      (range_preimage_ι_comp j (U ⊔ V) (U ⊓ V) hRange (inf_le_left.trans le_sup_left)) k)

open DCAG.Cohomology.Affine.HigherDirectImage in
/-- If `S` is affine, every affine open of `X` has the property `QcohImage f F`. -/
theorem qcohImage_of_isAffineOpen (f : X ⟶ S) [IsAffine S] (F : X.Modules) [F.IsQuasicoherent]
    (U : X.Opens) (hU : IsAffineOpen U) : QcohImage f F U := by
  intro Y j _ hrange n
  have hRange : j.opensRange = U := SetLike.coe_injective hrange
  have : IsAffine j.opensRange.toScheme := by rwa [hRange]
  have : IsAffine Y := IsAffine.of_isIso j.isoOpensRange.hom
  have : IsAffineHom (j ≫ f) := isAffineHom_of_isAffine _
  have : ((Scheme.Modules.pullback j).obj F).IsQuasicoherent :=
    AlgebraicGeometry.Scheme.Modules.isQuasicoherent_pullback j F
  exact isQuasicoherent_rightDerivedPlus_pushforward_of_isAffineHom (j ≫ f) _ n

/-! ### The theorem -/

/-- If `S` is affine and `f` is quasi-compact and quasi-separated, then `X` has the property
`QcohImage f F`. -/
theorem qcohImage_top (f : X ⟶ S) [IsAffine S] [QuasiCompact f] [QuasiSeparated f]
    (F : X.Modules) [F.IsQuasicoherent] : QcohImage f F ⊤ :=
  CompactOpenInduction.top_of_qcqs_over_affine (P := QcohImage f F)
    (fun U hU => qcohImage_of_isAffineOpen f F U hU)
    (fun U V _ _ hU hV hI => qcohImage_sup f F U V hU hV hI) f

/-- **Stacks 01XJ.** The higher direct images of a quasi-coherent module along a quasi-compact and
quasi-separated morphism to an affine scheme are quasi-coherent. -/
theorem isQuasicoherent_rightDerivedPlus_of_isAffine (f : X ⟶ S) [IsAffine S] [QuasiCompact f]
    [QuasiSeparated f] (F : X.Modules) [F.IsQuasicoherent] (p : ℤ) :
    (((Scheme.Modules.pushforward f).rightDerivedPlus p).obj F).IsQuasicoherent := by
  have h := qcohImage_top f F (𝟙 X) inferInstance (by simp) p
  simp only [Category.id_comp] at h
  exact (SheafOfModules.isQuasicoherent S.ringCatSheaf).prop_of_iso
    (((Scheme.Modules.pushforward f).rightDerivedPlus p).mapIso
      ((Scheme.Modules.pullbackId X).app F)) h

/-- **Stacks 01XJ.** The higher direct images of a quasi-coherent module along a quasi-compact and
quasi-separated morphism of schemes are quasi-coherent. -/
@[stacks 01XJ "quasicoherence", ega "III 1.4.10" "more general", ega "III 6.2.3" "special case"]
instance _root_.DCAG.AlgebraicGeometry.HigherDirectImageQcoh.isQuasicoherent_higherDirectImage
    (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f] (F : X.Modules) [F.IsQuasicoherent] (p : ℤ) :
    (((Scheme.Modules.pushforward f).rightDerivedPlus p).obj F).IsQuasicoherent :=
  HigherDirectImageQcoh.isQuasicoherent_rightDerivedPlus_of_affineOpens f F p fun V => by
    have : IsAffine (V : S.Opens).toScheme := V.2
    exact isQuasicoherent_rightDerivedPlus_of_isAffine (f ∣_ (V : S.Opens)) _ p

end DCAG.AlgebraicGeometry.QuasicoherentPushforwardInduction

end
