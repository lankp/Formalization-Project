/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/QuasiCoherent/Zariski.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Mon
public import SchemeTheory.Descent.FpqcQuasicoherent
public import SchemeTheory.Descent.QuasiCoherent.Effective
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentLocal

/-!
# Zariski descent of quasi-coherence

Let `f i : X i ⟶ S` be a family of open immersions whose images cover `S`.  Morphisms of sheaves of
modules on `S`, epimorphisms among them and quasi-coherence are local for this family.

## Main results

* `DCAG.Descent.hom_ext_of_pullback_map_eq`: a morphism is determined by its pullbacks.
* `DCAG.Descent.epi_of_pullback_map_epi`: a morphism is an epimorphism if its pullbacks are.
* `DCAG.Descent.isQuasicoherent_of_pullback_zariski`: a sheaf of modules is quasi-coherent if its
  pullbacks are.
* `DCAG.Descent.isEffective_of_essSurj_zariski`: quasi-coherent descent data are effective if
  descent data for sheaves of modules are.

## References

* [Stacks Project, Tag 00AK](https://stacks.math.columbia.edu/tag/00AK)
* [Stacks Project, Tag 023D](https://stacks.math.columbia.edu/tag/023D)
* [Stacks Project, Tag 023E](https://stacks.math.columbia.edu/tag/023E)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Bicategory Opposite TopologicalSpace

universe v u

namespace DCAG.Descent

section Separated

variable {S : Scheme.{u}} {M N : S.Modules}

/-- A morphism of sheaves of modules commutes with the restriction of sections. -/
theorem presheaf_map_app_apply (φ : M ⟶ N) {U V : S.Opens} (i : V ⟶ U) (x : Γ(M, U)) :
    N.presheaf.map i.op (φ.app U x) = φ.app V (M.presheaf.map i.op x) :=
  (NatTrans.naturality_apply φ.mapPresheaf i.op x).symm

/-- A morphism of sheaves of modules on a scheme is determined by its restrictions along a family
of open immersions whose images cover the scheme. -/
theorem hom_ext_of_restrictFunctor_map_eq {I : Type v} {X : I → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    [∀ i, IsOpenImmersion (f i)] (hf : ⨆ i, (f i).opensRange = ⊤) {φ ψ : M ⟶ N}
    (h : ∀ i, (Scheme.Modules.restrictFunctor (f i)).map φ =
      (Scheme.Modules.restrictFunctor (f i)).map ψ) :
    φ = ψ := by
  ext U x
  have hcover : U ≤ ⨆ i, ((f i).opensRange ⊓ U) := by
    simp only [← iSup_inf_eq, hf, top_inf_eq, le_refl]
  refine TopCat.Sheaf.eq_of_locally_eq' (⟨N.presheaf, N.isSheaf⟩ : TopCat.Sheaf Ab.{u} S)
    (fun i ↦ (f i).opensRange ⊓ U) U (fun i ↦ homOfLE inf_le_right) hcover _ _ fun i ↦ ?_
  have h' : φ.app (f i ''ᵁ (f i ⁻¹ᵁ U)) = ψ.app (f i ''ᵁ (f i ⁻¹ᵁ U)) :=
    congrArg (fun θ ↦ Scheme.Modules.Hom.app θ (f i ⁻¹ᵁ U)) (h i)
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf] at h'
  rw [presheaf_map_app_apply φ (homOfLE inf_le_right) x,
    presheaf_map_app_apply ψ (homOfLE inf_le_right) x, h']

/-- A morphism of sheaves of modules on a scheme is determined by its pullbacks along a family of
open immersions whose images cover the scheme. -/
theorem hom_ext_of_pullback_map_eq {I : Type v} {X : I → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    [∀ i, IsOpenImmersion (f i)] (hf : ⨆ i, (f i).opensRange = ⊤) {φ ψ : M ⟶ N}
    (h : ∀ i, (Scheme.Modules.pullback (f i)).map φ = (Scheme.Modules.pullback (f i)).map ψ) :
    φ = ψ := by
  refine hom_ext_of_restrictFunctor_map_eq f hf fun i ↦ ?_
  have key : ∀ θ : M ⟶ N, (Scheme.Modules.restrictFunctor (f i)).map θ =
      (Scheme.Modules.restrictFunctorIsoPullback (f i)).hom.app M ≫
        (Scheme.Modules.pullback (f i)).map θ ≫
          (Scheme.Modules.restrictFunctorIsoPullback (f i)).inv.app N := fun θ ↦ by
    rw [← NatTrans.naturality_assoc]
    simp
  rw [key φ, key ψ, h i]

/-- If morphisms out of `N` are detected by the functors `F i`, then `φ` is an epimorphism as soon
as every `F i` sends it to an epimorphism. -/
private theorem epi_of_forall_map_epi {I : Type v} {D : I → Type*} [∀ i, Category (D i)]
    (F : ∀ i, S.Modules ⥤ D i) (φ : M ⟶ N)
    (hext : ∀ {Q : S.Modules} {u v : N ⟶ Q}, (∀ i, (F i).map u = (F i).map v) → u = v)
    (h : ∀ i, Epi ((F i).map φ)) : Epi φ :=
  ⟨fun {_} _ _ huv ↦ hext fun i ↦ (cancel_epi ((F i).map φ)).mp <| by
    rw [← Functor.map_comp, ← Functor.map_comp, huv]⟩

/-- A morphism of sheaves of modules is an epimorphism if its pullbacks along a family of open
immersions whose images cover the scheme are epimorphisms. -/
theorem epi_of_pullback_map_epi {I : Type v} {X : I → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    [∀ i, IsOpenImmersion (f i)] (hf : ⨆ i, (f i).opensRange = ⊤) (φ : M ⟶ N)
    (h : ∀ i, Epi ((Scheme.Modules.pullback (f i)).map φ)) : Epi φ :=
  epi_of_forall_map_epi (fun i ↦ Scheme.Modules.pullback (f i)) φ
    (hom_ext_of_pullback_map_eq f hf) h

end Separated

section Quasicoherent

variable {S : Scheme.{u}} {I : Type v} {X : I → Scheme.{u}}

/-- If the restriction of a module along an open immersion is quasi-coherent, then so is its
restriction to the image. -/
theorem isQuasicoherent_restrict_opensRange_ι {Z : Scheme.{u}} (g : Z ⟶ S) [IsOpenImmersion g]
    (M : S.Modules) (h : ((Scheme.Modules.restrictFunctor g).obj M).IsQuasicoherent) :
    ((Scheme.Modules.restrictFunctor g.opensRange.ι).obj M).IsQuasicoherent := by
  have := h
  exact isQuasicoherent_of_iso
    (((Scheme.Modules.restrictFunctorCongr g.isoOpensRange_inv_comp).symm ≪≫
      Scheme.Modules.restrictFunctorComp g.isoOpensRange.inv g).app M).symm
    (show ((Scheme.Modules.restrictFunctor g.isoOpensRange.inv).obj
      ((Scheme.Modules.restrictFunctor g).obj M)).IsQuasicoherent from inferInstance)

/-- A sheaf of modules is quasi-coherent if its restrictions along a family of open immersions
whose images cover the scheme are quasi-coherent. -/
theorem isQuasicoherent_of_restrictFunctor_zariski (f : ∀ i, X i ⟶ S)
    [∀ i, IsOpenImmersion (f i)] (hf : ⨆ i, (f i).opensRange = ⊤) (M : S.Modules)
    (h : ∀ i, ((Scheme.Modules.restrictFunctor (f i)).obj M).IsQuasicoherent) :
    M.IsQuasicoherent :=
  DCAG.Modules.isQuasicoherent_of_restrict M (fun i ↦ (f i).opensRange) hf
    fun i ↦ isQuasicoherent_restrict_opensRange_ι (f i) M (h i)

/-- A sheaf of modules is quasi-coherent if its pullbacks along a family of open immersions whose
images cover the scheme are quasi-coherent. -/
theorem isQuasicoherent_of_pullback_zariski (f : ∀ i, X i ⟶ S)
    [∀ i, IsOpenImmersion (f i)] (hf : ⨆ i, (f i).opensRange = ⊤) (M : S.Modules)
    (h : ∀ i, ((Scheme.Modules.pullback (f i)).obj M).IsQuasicoherent) :
    M.IsQuasicoherent :=
  isQuasicoherent_of_restrictFunctor_zariski f hf M fun i ↦
    isQuasicoherent_of_iso ((Scheme.Modules.restrictFunctorIsoPullback (f i)).app M).symm (h i)

/-- For a family of open immersions whose images cover the target, if every descent datum for
sheaves of modules comes from a sheaf of modules, then every quasi-coherent descent datum is
effective. -/
theorem isEffective_of_essSurj_zariski (f : ∀ i, X i ⟶ S) [∀ i, IsOpenImmersion (f i)]
    (hf : ⨆ i, (f i).opensRange = ⊤)
    [(modulePullbackPseudofunctor.toDescentData f).EssSurj]
    (D : QuasicoherentDescentData f) : D.IsEffective :=
  isEffective_of_essSurj (isQuasicoherent_of_pullback_zariski f hf) D

end Quasicoherent

end DCAG.Descent
