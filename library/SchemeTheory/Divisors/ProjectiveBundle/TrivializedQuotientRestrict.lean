/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/TrivializedQuotientRestrict.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.LocalSectionShrink
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBundle.Basic
public import SchemeTheory.Divisors.ProjectiveBundle.TrivializedQuotient

/-!
# Restriction of a trivialized quotient to a smaller open

Let `q : F ⟶ L` be a morphism of modules on `X` and `W ≤ V` opens. The morphism `F ⟶ (V.ι)_*𝒪_V`
given by a trivialization of `L` over `V`, followed by restriction of functions, is the morphism
given by the restricted trivialization over `W`. Hence the local sections of the projective bundle
of `F` given by `q` are compatible with inclusions of affine opens.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjInvertibleLocus.restrictTrivializationOfLE`: the restriction of a
  trivialization.
* `DCAG.RelativeProj.trivializedQuotientHomOf`: the morphism given by a trivialization on the open
  subscheme.

## Main results

* `DCAG.AlgebraicGeometry.ProjInvertibleLocus.exists_overIsoUnit_restrictIsoUnitOfOverIsoUnit_eq`: a
  trivialization on the open subscheme comes from one on the restricted site.
* `DCAG.RelativeProj.trivializedQuotientHomOf_restrict`: compatibility with restriction.
* `DCAG.RelativeProj.homOfLE_comp_localSection_eq`: the local section over `V` restricts to the one
  over `W`.

## References

* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open DCAG.AlgebraicGeometry.ProjInvertibleLocus

universe u

namespace DCAG.CategoryTheory

/-- The composite of `A`, `A.symm ≪≫ t ≪≫ B.symm` and `B` is `t`. -/
public theorem trans_symm_trans_symm_trans {C : Type*}
    [_root_.CategoryTheory.Category C] {a b c d : C} (A : a ≅ b) (B : c ≅ d) (t : a ≅ d) :
    A ≪≫ (A.symm ≪≫ t ≪≫ B.symm) ≪≫ B = t := by
  ext
  simp

end DCAG.CategoryTheory

namespace DCAG.AlgebraicGeometry.ProjInvertibleLocus

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf

variable {X : Scheme.{u}} (U : X.Opens)

/-- Every trivialization of `M` on the open subscheme `U` comes from one on the restricted site. -/
public theorem exists_overIsoUnit_restrictIsoUnitOfOverIsoUnit_eq (M : X.Modules)
    (t : (Scheme.Modules.restrictFunctor U.ι).obj M ≅
      SheafOfModules.unit U.toScheme.ringCatSheaf) :
    ∃ e : M.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U),
      restrictIsoUnitOfOverIsoUnit U M e = t :=
  ⟨(Scheme.Modules.overEquiv U).fullyFaithfulFunctor.preimageIso
      ((restrictIsoOverEquiv U M).symm ≪≫ t ≪≫
        (TopologicalSpace.Opens.sheafOfModulesEquivOverUnit U X.ringCatSheaf).symm),
    Eq.trans
      (congrArg (fun i ↦ restrictIsoOverEquiv U M ≪≫ i ≪≫
          TopologicalSpace.Opens.sheafOfModulesEquivOverUnit U X.ringCatSheaf)
        (Iso.ext ((Scheme.Modules.overEquiv U).fullyFaithfulFunctor.map_preimage
          ((restrictIsoOverEquiv U M).symm ≪≫ t ≪≫
            (TopologicalSpace.Opens.sheafOfModulesEquivOverUnit U X.ringCatSheaf).symm).hom)))
      (DCAG.CategoryTheory.trans_symm_trans_symm_trans _ _ t)⟩

/-- The restriction of a trivialization from an open `V` to an open `W ≤ V`. -/
public def restrictTrivializationOfLE {W V : X.Opens} (hWV : W ≤ V) (M : X.Modules)
    (t : (Scheme.Modules.restrictFunctor V.ι).obj M ≅
      SheafOfModules.unit V.toScheme.ringCatSheaf) :
    (Scheme.Modules.restrictFunctor W.ι).obj M ≅
      SheafOfModules.unit W.toScheme.ringCatSheaf :=
  ((Scheme.Modules.restrictFunctorCongr (X.homOfLE_ι hWV)).app M).symm ≪≫
    (Scheme.Modules.restrictFunctorComp (X.homOfLE hWV) V.ι).app M ≪≫
    (Scheme.Modules.restrictFunctor (X.homOfLE hWV)).mapIso t ≪≫
    Scheme.Modules.restrictUnitIso (X.homOfLE hWV)

/-- The restricted trivialization on sections: the trivialization over `V` on the image of an open
`T` of `W`. -/
public theorem restrictTrivializationOfLE_hom_app {W V : X.Opens} (hWV : W ≤ V) (M : X.Modules)
    (t : (Scheme.Modules.restrictFunctor V.ι).obj M ≅
      SheafOfModules.unit V.toScheme.ringCatSheaf) (T : W.toScheme.Opens)
    (x : ((Scheme.Modules.restrictFunctor W.ι).obj M).val.obj (op T))
    (hle : V.ι ''ᵁ (X.homOfLE hWV ''ᵁ T) ≤ W.ι ''ᵁ T) :
    (restrictTrivializationOfLE hWV M t).hom.val.app (op T) x =
      ((X.homOfLE hWV).appIso T).hom
        (t.hom.val.app (op (X.homOfLE hWV ''ᵁ T)) (M.val.map (homOfLE hle).op x)) := by
  refine congrArg (fun z ↦ ((X.homOfLE hWV).appIso T).hom
      (t.hom.val.app (op (X.homOfLE hWV ''ᵁ T)) z)) ?_
  have hcomp : (X.homOfLE hWV ≫ V.ι) ''ᵁ T = V.ι ''ᵁ (X.homOfLE hWV ''ᵁ T) :=
    Scheme.Hom.comp_image (X.homOfLE hWV) V.ι T
  have h1 : V.ι ''ᵁ (X.homOfLE hWV ''ᵁ T) ≤ (X.homOfLE hWV ≫ V.ι) ''ᵁ T := le_of_eq hcomp.symm
  have h2 : (X.homOfLE hWV ≫ V.ι) ''ᵁ T ≤ W.ι ''ᵁ T := (le_of_eq hcomp).trans hle
  exact (PresheafOfModules.map_comp_apply M.val (homOfLE h2).op (homOfLE h1).op x).symm

end DCAG.AlgebraicGeometry.ProjInvertibleLocus

namespace DCAG.RelativeProj

open DCAG.AlgebraicGeometry.ProjF1Dehomogenization
open DCAG.AlgebraicGeometry.ProjInvertibleLocus

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf

variable {X : Scheme.{u}} {F L : X.Modules}

/-- The morphism `F ⟶ (U.ι)_*𝒪_U` given by `q : F ⟶ L` and a trivialization of `L` on the open
subscheme `U`. -/
public def trivializedQuotientHomOf (U : X.Opens) (q : F ⟶ L)
    (t : (Scheme.Modules.restrictFunctor U.ι).obj L ≅
      SheafOfModules.unit U.toScheme.ringCatSheaf) : F ⟶ pushforwardUnit U.ι :=
  (Scheme.Modules.restrictAdjunction U.ι).homEquiv F
      (SheafOfModules.unit U.toScheme.ringCatSheaf)
    ((Scheme.Modules.restrictFunctor U.ι).map q ≫ t.hom)

/-- The value of `trivializedQuotientHomOf U q t` on a section over `S`: its restriction to `S ∩ U`,
then `q` and the trivialization. -/
public theorem ofPushforwardUnit_trivializedQuotientHomOf_app (U : X.Opens) (q : F ⟶ L)
    (t : (Scheme.Modules.restrictFunctor U.ι).obj L ≅
      SheafOfModules.unit U.toScheme.ringCatSheaf) (S : X.Opensᵒᵖ) (m : F.val.obj S) :
    ofPushforwardUnit U.ι ((trivializedQuotientHomOf U q t).val.app S m) =
      t.hom.val.app (op (U.ι ⁻¹ᵁ S.unop))
        (q.val.app (op (U.ι ''ᵁ (U.ι ⁻¹ᵁ S.unop)))
          (F.val.map (homOfLE (U.ι.image_preimage_le S.unop)).op m)) :=
  rfl

/-- The image in `X` of an open of `W` does not depend on whether it is taken in `W` or in `V`. -/
private theorem image_homOfLE {W V : X.Opens} (hWV : W ≤ V) (T : W.toScheme.Opens) :
    V.ι ''ᵁ (X.homOfLE hWV ''ᵁ T) = W.ι ''ᵁ T := by
  simp [← Scheme.Hom.comp_image]

/-- The trace on `W` of an open `S` of `X` lies in its trace on `V`. -/
private theorem image_homOfLE_preimage_le {W V : X.Opens} (hWV : W ≤ V) (S : X.Opens) :
    X.homOfLE hWV ''ᵁ (W.ι ⁻¹ᵁ S) ≤ V.ι ⁻¹ᵁ S := by
  rw [← Scheme.Hom.preimage_image_eq V.ι (X.homOfLE hWV ''ᵁ (W.ι ⁻¹ᵁ S)), image_homOfLE]
  exact fun x hx ↦ W.ι.image_preimage_le S hx

/-- Restriction to the trace on `W` commutes with `q`. -/
private theorem map_app_map_eq {W V : X.Opens} (hWV : W ≤ V) (q : F ⟶ L) (S : X.Opens)
    (m : F.val.obj (op S)) :
    (L.val.map (homOfLE (image_homOfLE hWV (W.ι ⁻¹ᵁ S)).le).op)
        (q.val.app (op (W.ι ''ᵁ W.ι ⁻¹ᵁ S))
          (F.val.map (homOfLE (W.ι.image_preimage_le S)).op m)) =
      ((Scheme.Modules.restrictFunctor V.ι).obj L).val.map
        (homOfLE (image_homOfLE_preimage_le hWV S)).op
        (q.val.app (op (V.ι ''ᵁ V.ι ⁻¹ᵁ S))
          (F.val.map (homOfLE (V.ι.image_preimage_le S)).op m)) := by
  refine Eq.trans (PresheafOfModules.naturality_apply q.val
    (homOfLE (image_homOfLE hWV (W.ι ⁻¹ᵁ S)).le).op
    (F.val.map (homOfLE (W.ι.image_preimage_le S)).op m)).symm ?_
  refine Eq.trans ?_ (PresheafOfModules.naturality_apply q.val
    (V.ι.opensFunctor.map (homOfLE (image_homOfLE_preimage_le hWV S))).op
    (F.val.map (homOfLE (V.ι.image_preimage_le S)).op m))
  refine congrArg (q.val.app (op (V.ι ''ᵁ (X.homOfLE hWV ''ᵁ W.ι ⁻¹ᵁ S)))) ?_
  exact (PresheafOfModules.map_comp_apply F.val (homOfLE (W.ι.image_preimage_le S)).op
      (homOfLE (image_homOfLE hWV (W.ι ⁻¹ᵁ S)).le).op m).symm.trans
    (PresheafOfModules.map_comp_apply F.val (homOfLE (V.ι.image_preimage_le S)).op
      (V.ι.opensFunctor.map (homOfLE (image_homOfLE_preimage_le hWV S))).op m)

/-- Restriction of functions from the trace on `V` to the trace on `W`, in two steps. -/
private theorem map_comp_appIso_hom {W V : X.Opens} (hWV : W ≤ V) (S : X.Opens) :
    V.toScheme.presheaf.map (homOfLE (image_homOfLE_preimage_le hWV S)).op ≫
      ((X.homOfLE hWV).appIso (W.ι ⁻¹ᵁ S)).hom =
      resAppLE V.ι (X.homOfLE hWV) (X.homOfLE_ι hWV) S := by
  rw [Scheme.Hom.appIso_hom']
  exact Scheme.Hom.map_appLE _ _ _

/-- The morphism `F ⟶ (V.ι)_*𝒪_V` given by a trivialization over `V`, followed by restriction of
functions to `W`, is the morphism given by the restricted trivialization. -/
public theorem trivializedQuotientHomOf_restrict {W V : X.Opens} (hWV : W ≤ V) (q : F ⟶ L)
    (t : (Scheme.Modules.restrictFunctor V.ι).obj L ≅
      SheafOfModules.unit V.toScheme.ringCatSheaf) :
    trivializedQuotientHomOf V q t ≫
        pushforwardUnitRes V.ι (X.homOfLE hWV) (X.homOfLE_ι hWV) =
      trivializedQuotientHomOf W q (restrictTrivializationOfLE hWV L t) := by
  refine SheafOfModules.hom_ext (PresheafOfModules.Hom.ext ?_)
  funext S
  ext m
  refine ofPushforwardUnit_injective W.ι ?_
  let y := q.val.app (op (V.ι ''ᵁ V.ι ⁻¹ᵁ S.unop))
    (F.val.map (homOfLE (V.ι.image_preimage_le S.unop)).op m)
  have hr := (restrictTrivializationOfLE_hom_app hWV L t (W.ι ⁻¹ᵁ S.unop) _
    (image_homOfLE hWV _).le).trans (congrArg (fun z ↦ ((X.homOfLE hWV).appIso _).hom
      (t.hom.val.app (op (X.homOfLE hWV ''ᵁ W.ι ⁻¹ᵁ S.unop)) z))
      (map_app_map_eq hWV q S.unop m))
  have hn := congrArg ((X.homOfLE hWV).appIso (W.ι ⁻¹ᵁ S.unop)).hom
    (PresheafOfModules.naturality_apply t.hom.val
      (homOfLE (image_homOfLE_preimage_le hWV S.unop)).op y)
  have hf := congrArg (fun φ : V.toScheme.presheaf.obj (op (V.ι ⁻¹ᵁ S.unop)) ⟶
      W.toScheme.presheaf.obj (op (W.ι ⁻¹ᵁ S.unop)) ↦
    φ (t.hom.val.app (op (V.ι ⁻¹ᵁ S.unop)) y)) (map_comp_appIso_hom hWV S.unop)
  refine (ofPushforwardUnit_pushforwardUnitRes_app V.ι (X.homOfLE hWV) (X.homOfLE_ι hWV) S
    ((trivializedQuotientHomOf V q t).val.app S m)).trans ?_
  refine (congrArg (resAppLE V.ι (X.homOfLE hWV) (X.homOfLE_ι hWV) S.unop).hom
    (ofPushforwardUnit_trivializedQuotientHomOf_app V q t S m)).trans ?_
  exact hf.symm.trans (hn.symm.trans (hr.symm.trans
    (ofPushforwardUnit_trivializedQuotientHomOf_app W q _ S m).symm))

/-- The morphism given by a trivialization over `V`, followed by restriction of functions to `W`, is
the one given by some trivialization over `W`. -/
public theorem exists_trivializedQuotientHom_res {W V : X.Opens} (hWV : W ≤ V) (q : F ⟶ L)
    (e : L.over V ≅ SheafOfModules.unit (X.ringCatSheaf.over V)) :
    ∃ e'' : L.over W ≅ SheafOfModules.unit (X.ringCatSheaf.over W),
      trivializedQuotientHom V q e ≫
          pushforwardUnitRes V.ι (X.homOfLE hWV) (X.homOfLE_ι hWV) =
        trivializedQuotientHom W q e'' := by
  obtain ⟨e'', he''⟩ := exists_overIsoUnit_restrictIsoUnitOfOverIsoUnit_eq W L
    (restrictTrivializationOfLE hWV L (restrictIsoUnitOfOverIsoUnit V L e))
  refine ⟨e'', Eq.trans (trivializedQuotientHomOf_restrict hWV q
    (restrictIsoUnitOfOverIsoUnit V L e)) ?_⟩
  exact congrArg (trivializedQuotientHomOf W q) he''.symm

/-- The local section of `𝐏(F) ⟶ X` over an affine open `V` restricts to the local section over an
affine open `W ≤ V`, for all trivializations of `L`. -/
public theorem homOfLE_comp_localSection_eq {W V : X.Opens} [F.IsQuasicoherent] (q : F ⟶ L)
    (e : L.over V ≅ SheafOfModules.unit (X.ringCatSheaf.over V))
    (e' : L.over W ≅ SheafOfModules.unit (X.ringCatSheaf.over W)) (hWV : W ≤ V)
    (hW : IsAffineOpen W) (hV : IsAffineOpen V)
    (hq : Function.Surjective (q.val.app (op V)))
    (hq' : Function.Surjective (q.val.app (op W))) :
    X.homOfLE hWV ≫ localSection V q e hV hq = localSection W q e' hW hq' :=
  let ⟨e'', he''⟩ := exists_trivializedQuotientHom_res hWV q e
  homOfLE_comp_localSection_of_trivializedQuotientHom_res q e e' hWV hW hV hq hq' e'' he''

end DCAG.RelativeProj

end
