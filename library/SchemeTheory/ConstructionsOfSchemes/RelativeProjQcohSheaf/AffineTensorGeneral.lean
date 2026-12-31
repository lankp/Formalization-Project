/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/AffineTensorGeneral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorCoherence
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineTensorRecovery
public import SchemeTheory.Schemes.RelativeProjQcohSheaf.AffineHomRecovery

/-!
# Global sections of a tensor product on an affine scheme

Let `S` be an affine scheme and `F` and `G` quasi-coherent `𝒪_S`-modules.  The global
sections of `F ⊗ G` are spanned by the pure tensors of global sections.  Hence a morphism from the
pullback of `F ⊗ G` is determined by its values on these.

## Main definitions

* `DCAG.AlgebraicGeometry.AffineTensorGeneral.gammaTmul`: the pure tensor of two global sections.
* `DCAG.AlgebraicGeometry.AffineTensorGeneral.pullbackTmul`: the pure tensor of their pullbacks.

## Main results

* `DCAG.AlgebraicGeometry.AffineTensorGeneral.span_gammaTmul_eq_top`: the pure tensors span.
* `DCAG.AlgebraicGeometry.AffineTensorGeneral.pullback_hom_ext` and
  `DCAG.AlgebraicGeometry.AffineTensorGeneral.tensor_hom_ext_of_sections`: the determination of
  morphisms.

## Implementation notes

The statements are carried from `Spec Γ(S, 𝒪_S)`, where they are those of the module
`AffineTensorRecovery`, along the isomorphism `Spec Γ(S, 𝒪_S) ≅ S`.

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CE](https://stacks.math.columbia.edu/tag/01CE)
* [Stacks Project, Tag 01I8](https://stacks.math.columbia.edu/tag/01I8)
* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry MonoidalCategory
open scoped AlgebraicGeometry TensorProduct

universe u

namespace DCAG.AlgebraicGeometry.AffineTensorGeneral

open DCAG.RingedSpace (structureRingSheaf pullbackFunctor pullbackUnit)
open DCAG.PullbackTensorCoherence (tmul pullbackTensorComparison inv_val_app_apply
  val_app_inv_val_app pullbackTensorComparison_pullbackUnit)

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

attribute [local instance] DCAG.Algebraization.sectionsModuleΓ
  DCAG.Algebraization.sectionsModuleΓSheaf DCAG.Algebraization.sectionsSMulCommClassΓ
  DCAG.Algebraization.sectionsModuleΓPresheaf
  DCAG.Algebraization.sectionsModuleΓSheafPresheaf
  DCAG.Algebraization.sectionsModuleΓSheafVal

variable {S : Scheme.{u}} [IsAffine S]

/-- The isomorphism `Spec Γ(S, 𝒪_S) ⟶ S` for an affine scheme `S`. -/
abbrev fromSpecTop (S : Scheme.{u}) [IsAffine S] : Spec Γ(S, ⊤) ⟶ S :=
  (isAffineOpen_top S).fromSpec

/-- A module on `S`, as a sheaf of modules on the ringed space of `S`. -/
abbrev ofScheme (F : S.Modules) : SheafOfModules.{u} (structureRingSheaf S.toRingedSpace) := F

/-- The tensor product of two modules on `S`, as a sheaf of modules on the ringed space of `S`. -/
abbrev tensorSheafMod (F G : S.Modules) :
    SheafOfModules.{u} (structureRingSheaf S.toRingedSpace) := ofScheme F ⊗ ofScheme G

/-- The tensor product of two modules on `S`. -/
abbrev tensorMod (F G : S.Modules) : S.Modules := tensorSheafMod F G

/-- The tensor product of two quasi-coherent modules is quasi-coherent ([Stacks, Tag 01CE]). -/
instance isQuasicoherent_tensorMod (F G : S.Modules) [F.IsQuasicoherent] [G.IsQuasicoherent] :
    (tensorMod F G).IsQuasicoherent :=
  @AffineTensorRecovery.isQuasicoherent_tensorObj S.toRingedSpace (ofScheme F) (ofScheme G) ‹_› ‹_›

/-- The pure tensor of two global sections, as a global section of `F ⊗ G`. -/
@[sga "3 VIIA 3.1.2"]
def gammaTmul (F G : S.Modules) (s : Γ(F, ⊤)) (t : Γ(G, ⊤)) : Γ(tensorMod F G, ⊤) :=
  tmul S.toRingedSpace (ofScheme F) (ofScheme G) (op ⊤) s t

/-- The pullback of a module along `Spec Γ(S, 𝒪_S) ⟶ S`. -/
abbrev pullbackMod (M : S.Modules) : (Spec Γ(S, ⊤)).Modules :=
  (pullbackFunctor (fromSpecTop S).toLRSHom.toShHom).obj (ofScheme M)

/-- The pullback of a quasi-coherent module along `Spec Γ(S, 𝒪_S) ⟶ S` is quasi-coherent. -/
instance isQuasicoherent_pullbackMod (M : S.Modules) [M.IsQuasicoherent] :
    (pullbackMod M).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent (Spec Γ(S, ⊤)).ringCatSheaf).prop_of_iso
    ((Scheme.Modules.restrictFunctorIsoPullback (fromSpecTop S)).app M) inferInstance

/-- The pullback of a global section along `Spec Γ(S, 𝒪_S) ⟶ S`. -/
def unitTop (M : S.Modules) (x : Γ(M, ⊤)) : Γ(pullbackMod M, ⊤) :=
  pullbackUnit (fromSpecTop S).toLRSHom.toShHom (ofScheme M) (op ⊤) x

/-- The map `unitTop` is additive. -/
theorem unitTop_add (M : S.Modules) (x y : Γ(M, ⊤)) :
    unitTop M (x + y) = unitTop M x + unitTop M y :=
  DCAG.RingedSpace.pullbackUnit_add _ (ofScheme M) (op ⊤) x y

/-- The map `unitTop` is `AlgebraicGeometry.Scheme.Modules.pullbackSection` on global sections. -/
theorem unitTop_eq_pullbackSection (M : S.Modules) (x : Γ(M, ⊤)) :
    unitTop M x = Scheme.Modules.pullbackSection (fromSpecTop S) M ⊤ ⊤ le_top x :=
  (Scheme.Modules.pullbackSection_top (fromSpecTop S) M le_top x).symm

/-- The map `unitTop` in terms of the isomorphism of sections of a module on an affine open. -/
theorem unitTop_eq (M : S.Modules) (x : Γ(M, ⊤)) :
    unitTop M x =
      ((Scheme.Modules.restrictFunctorIsoPullback (fromSpecTop S)).hom.app M).app ⊤
        ((affineSectionsLinearEquiv M (isAffineOpen_top S)).symm x) := by
  have h := restrictFunctorIsoPullback_hom_app_pullbackSection M
    (isAffineOpen_top S) le_top ((affineSectionsLinearEquiv M (isAffineOpen_top S)).symm x)
  rw [LinearEquiv.apply_symm_apply] at h
  exact (unitTop_eq_pullbackSection M x).trans h.symm

/-- The map `unitTop` is bijective. -/
theorem unitTop_bijective (M : S.Modules) : Function.Bijective (unitTop (S := S) M) := by
  rw [show unitTop (S := S) M = _ from funext (unitTop_eq M)]
  exact (ConcreteCategory.bijective_of_isIso _).comp
    (affineSectionsLinearEquiv M (isAffineOpen_top S)).symm.bijective

/-- The comparison of the pullback of `F ⊗ G` with the tensor product of the pullbacks, on global
sections. -/
def comparisonTop (F G : S.Modules) (y : Γ(pullbackMod (tensorMod F G), ⊤)) :
    Γ(AffineTensorRecovery.tensorMod (pullbackMod F) (pullbackMod G), ⊤) :=
  (pullbackTensorComparison (fromSpecTop S).toLRSHom.toShHom
    (ofScheme F) (ofScheme G)).val.app (op ⊤) y

/-- The map `comparisonTop` is additive. -/
theorem comparisonTop_add (F G : S.Modules) (y z : Γ(pullbackMod (tensorMod F G), ⊤)) :
    comparisonTop F G (y + z) = comparisonTop F G y + comparisonTop F G z :=
  map_add _ _ _

/-- The map `comparisonTop` is bijective. -/
theorem comparisonTop_bijective (F G : S.Modules) :
    Function.Bijective (comparisonTop (S := S) F G) :=
  Function.bijective_iff_has_inverse.2
    ⟨fun z ↦ (inv (pullbackTensorComparison (fromSpecTop S).toLRSHom.toShHom
        (ofScheme F) (ofScheme G))).val.app (op ⊤) z,
      fun a ↦ inv_val_app_apply _ (op ⊤) a, fun z ↦ val_app_inv_val_app _ (op ⊤) z⟩

/-- The comparison sends the pullback of a pure tensor to the pure tensor of the pullbacks. -/
theorem comparisonTop_unitTop_gammaTmul (F G : S.Modules) (a : Γ(F, ⊤)) (b : Γ(G, ⊤)) :
    comparisonTop F G (unitTop (tensorMod F G) (gammaTmul F G a b)) =
      AffineTensorRecovery.gammaTmul (pullbackMod F) (pullbackMod G) (unitTop F a)
        (unitTop G b) :=
  pullbackTensorComparison_pullbackUnit (fromSpecTop S).toLRSHom.toShHom
    (ofScheme F) (ofScheme G) (op ⊤) a b

/-- The composite of `unitTop` and `comparisonTop` is additive. -/
private theorem comparisonTop_unitTop_add (F G : S.Modules) (x y : Γ(tensorMod F G, ⊤)) :
    comparisonTop F G (unitTop (tensorMod F G) (x + y)) =
      comparisonTop F G (unitTop (tensorMod F G) x) +
        comparisonTop F G (unitTop (tensorMod F G) y) := by
  rw [unitTop_add, comparisonTop_add]

/-- Every global section of the tensor product of the pullbacks is the image of an element of the
span of the pure tensors. -/
private theorem exists_mem_span_gammaTmul_comparison_eq (F G : S.Modules)
    [F.IsQuasicoherent] [G.IsQuasicoherent]
    (z : Γ(pullbackMod F, ⊤) ⊗[Γ(S, ⊤)] Γ(pullbackMod G, ⊤)) :
    ∃ x ∈ Submodule.span Γ(S, ⊤)
        (Set.range fun p : Γ(F, ⊤) × Γ(G, ⊤) ↦ gammaTmul F G p.1 p.2),
      comparisonTop F G (unitTop (tensorMod F G) x) =
        AffineTensorRecovery.gammaTensorEquiv (pullbackMod F) (pullbackMod G) z := by
  induction z using TensorProduct.inductionOn with
  | tmul s t =>
      obtain ⟨a, ha⟩ := (unitTop_bijective F).surjective s
      obtain ⟨b, hb⟩ := (unitTop_bijective G).surjective t
      exact ⟨gammaTmul F G a b, Submodule.subset_span ⟨(a, b), rfl⟩, by
        rw [comparisonTop_unitTop_gammaTmul, ha, hb, AffineTensorRecovery.gammaTensorEquiv_tmul]⟩
  | add z₁ z₂ ih₁ ih₂ =>
      obtain ⟨x₁, hx₁, e₁⟩ := ih₁
      obtain ⟨x₂, hx₂, e₂⟩ := ih₂
      exact ⟨x₁ + x₂, Submodule.add_mem _ hx₁ hx₂, by
        rw [comparisonTop_unitTop_add, e₁, e₂, map_add]⟩

/-- The global sections of `F ⊗ G` are spanned by the pure tensors of global sections. -/
theorem span_gammaTmul_eq_top (F G : S.Modules) [F.IsQuasicoherent] [G.IsQuasicoherent] :
    Submodule.span Γ(S, ⊤)
        (Set.range fun p : Γ(F, ⊤) × Γ(G, ⊤) ↦ gammaTmul F G p.1 p.2) = ⊤ := by
  refine le_antisymm le_top fun x _ ↦ ?_
  obtain ⟨z, hz⟩ :=
    (AffineTensorRecovery.gammaTensorEquiv (pullbackMod F) (pullbackMod G)).surjective
      (comparisonTop F G (unitTop (tensorMod F G) x))
  obtain ⟨x', hx', e⟩ := exists_mem_span_gammaTmul_comparison_eq F G z
  have hbij : Function.Bijective
      (fun x : Γ(tensorMod F G, ⊤) ↦ comparisonTop F G (unitTop (tensorMod F G) x)) :=
    (comparisonTop_bijective F G).comp (unitTop_bijective (tensorMod F G))
  exact hbij.injective (e.trans hz) ▸ hx'

/-- Let `g : T ⟶ S` be a morphism to an affine scheme.  Two morphisms `g^*(F ⊗ G) ⟶ N` are equal if
they agree on the pure tensors of global sections. -/
theorem pullback_hom_ext {T : Scheme.{u}} (g : T ⟶ S)
    (F G : S.Modules) [F.IsQuasicoherent] [G.IsQuasicoherent]
    (N : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
    {h h' : (pullbackFunctor g.toLRSHom.toShHom).obj (tensorMod F G) ⟶ N}
    (hyp : ∀ (s : Γ(F, ⊤)) (t : Γ(G, ⊤)),
      AffineHomRecovery.sectionsMap g (tensorMod F G) N h (gammaTmul F G s t) =
        AffineHomRecovery.sectionsMap g (tensorMod F G) N h' (gammaTmul F G s t)) :
    h = h' := by
  refine AffineHomRecovery.hom_ext g (tensorMod F G) N ?_
  have heq : AffineHomRecovery.sectionsMap g (tensorMod F G) N h =
      AffineHomRecovery.sectionsMap g (tensorMod F G) N h' :=
    LinearMap.ext_on (span_gammaTmul_eq_top F G) (by rintro y ⟨p, rfl⟩; exact hyp p.1 p.2)
  exact fun x ↦ DFunLike.congr_fun heq x

section Tensored

open RingedSpaceModuleAdjunction (opensMap)

variable {T : Scheme.{u}} (g : T ⟶ S)

/-- The pullback `g^*M`, as a sheaf of modules on the ringed space of `T`. -/
abbrev pullbackSheafMod (M : S.Modules) :
    SheafOfModules.{u} (structureRingSheaf T.toRingedSpace) :=
  (pullbackFunctor g.toLRSHom.toShHom).obj (ofScheme M)

/-- The pure tensor of the pullbacks of two global sections, as a section of `g^*F ⊗ g^*G`. -/
def pullbackTmul (F G : S.Modules) (s : Γ(F, ⊤)) (t : Γ(G, ⊤)) :
    (pullbackSheafMod g F ⊗ pullbackSheafMod g G).val.obj
      ((opensMap g.toLRSHom.toShHom).op.obj (op ⊤)) :=
  tmul T.toRingedSpace (pullbackSheafMod g F) (pullbackSheafMod g G)
    ((opensMap g.toLRSHom.toShHom).op.obj (op ⊤))
    (pullbackUnit g.toLRSHom.toShHom (ofScheme F) (op ⊤) s)
    (pullbackUnit g.toLRSHom.toShHom (ofScheme G) (op ⊤) t)

omit [IsAffine S] in
/-- The values of a morphism from `g^*F ⊗ g^*G` on the pure tensors of pullbacks are those of its
composite with the comparison on pure tensors. -/
theorem sectionsMap_comparison_comp (F G : S.Modules)
    (N : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
    (u : pullbackSheafMod g F ⊗ pullbackSheafMod g G ⟶ N) (s : Γ(F, ⊤)) (t : Γ(G, ⊤)) :
    AffineHomRecovery.sectionsMap g (tensorMod F G) N
        (pullbackTensorComparison g.toLRSHom.toShHom (ofScheme F) (ofScheme G) ≫ u)
        (gammaTmul F G s t) =
      u.val.app ((opensMap g.toLRSHom.toShHom).op.obj (op ⊤)) (pullbackTmul g F G s t) := by
  refine (SheafOfModules.GradedAlgebra.homEquiv_val_app g.toLRSHom.toShHom
    (pullbackTensorComparison g.toLRSHom.toShHom (ofScheme F) (ofScheme G) ≫ u) (op ⊤)
    (gammaTmul F G s t)).trans ?_
  refine (SheafOfModules.comp_val_app_apply _ _ _ _).trans ?_
  exact congrArg (u.val.app ((opensMap g.toLRSHom.toShHom).op.obj (op ⊤)))
    (pullbackTensorComparison_pullbackUnit g.toLRSHom.toShHom
      (ofScheme F) (ofScheme G) (op ⊤) s t)

/-- Let `g : T ⟶ S` be a morphism to an affine scheme.  Two morphisms `g^*F ⊗ g^*G ⟶ N` are equal if
they agree on the pure tensors of pullbacks of global sections. -/
theorem tensor_hom_ext_of_sections (F G : S.Modules)
    [F.IsQuasicoherent] [G.IsQuasicoherent]
    (N : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
    {u u' : pullbackSheafMod g F ⊗ pullbackSheafMod g G ⟶ N}
    (hyp : ∀ (s : Γ(F, ⊤)) (t : Γ(G, ⊤)),
      u.val.app ((opensMap g.toLRSHom.toShHom).op.obj (op ⊤)) (pullbackTmul g F G s t) =
        u'.val.app ((opensMap g.toLRSHom.toShHom).op.obj (op ⊤)) (pullbackTmul g F G s t)) :
    u = u' := by
  have hc : pullbackTensorComparison g.toLRSHom.toShHom (ofScheme F) (ofScheme G) ≫ u =
      pullbackTensorComparison g.toLRSHom.toShHom (ofScheme F) (ofScheme G) ≫ u' :=
    pullback_hom_ext g F G N fun s t ↦ by
      rw [sectionsMap_comparison_comp, sectionsMap_comparison_comp]
      exact hyp s t
  have hiso : IsIso (pullbackTensorComparison g.toLRSHom.toShHom (ofScheme F) (ofScheme G)) :=
    DCAG.PullbackTensorCoherence.isIso_pullbackTensorComparison _ _ _
  exact (@IsIso.epi_of_iso _ _ _ _ _ hiso).left_cancellation u u' hc

end Tensored

end DCAG.AlgebraicGeometry.AffineTensorGeneral
