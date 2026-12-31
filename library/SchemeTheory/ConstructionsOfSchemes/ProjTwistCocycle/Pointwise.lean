/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjTwistCocycle/Pointwise.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ChartTransNonNested.TwistCocycle
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistCocycle.Trivialisation
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistCompTwistMap.Fibre

/-!
# The cocycle condition for the twists on the relative `Proj`

Let `A` be a quasi-coherent graded algebra over a scheme `S`. For affine opens `W ⊆ W' ⊆ U`, the
isomorphisms of the pullbacks of `𝒪(n)` between `Proj A(U)`, `Proj A(W')` and `Proj A(W)` satisfy
the cocycle condition [Stacks, Tag 01MZ]. So the twists glue to a module on the relative `Proj` for
every integer `n`.

## Main results

* `twistTranspose_app_val`: the value of `twistTranspose` of a section `a` at a point `y` is the
  image of the value of `a` at the image of `y` under the homomorphism of the homogeneous fractions.
* `basePoint_of_section`: if the inclusion of the domain of definition of `Proj ℬ ⇢ Proj 𝒜` has a
  section `p`, the image of a point is its image under the composite `g` of `p` with the morphism to
  `Proj 𝒜`.
* `res_eq_comp`: for opens `W ⊆ W' ⊆ U`, the restriction `A(U) ⟶ A(W)` is the composite of the
  restrictions through `A(W')`.
* `twistTranspose_comp`: for homomorphisms of graded rings with `ξ = χ ∘ φ` which define morphisms
  on all of `Proj`, the adjoints of the isomorphisms of the twists satisfy the cocycle condition.
* `transposed_cocycle`: for affine opens `W ⊆ W' ⊆ U`, the adjoints of the isomorphisms of the
  twists satisfy the cocycle condition.
* `isCocycle`: for affine opens `W ⊆ W' ⊆ U`, the isomorphisms of the twists satisfy the cocycle
  condition.
* `pushNested_comp`: for affine opens `W ⊆ W' ⊆ U`, the morphisms between the direct images of the
  twists on the relative `Proj` satisfy the cocycle condition.
* `isComposite_cmpNested`: for affine opens `W ⊆ W' ⊆ U`, the isomorphisms over `W` between the
  direct images of the twists satisfy the cocycle condition.

## References

* [Stacks Project, Tag 01MZ](https://stacks.math.columbia.edu/tag/01MZ)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01NP](https://stacks.math.columbia.edu/tag/01NP)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjShared
open DCAG.AlgebraicGeometry.ProjTwistChain
open DCAG.AlgebraicGeometry.ProjTwistCompare
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.TwistBaseChange

namespace DCAG.AlgebraicGeometry.ProjTwistCocycle

universe u

/-! ### Morphisms on sections -/

section Generic

variable {X Z Y : Scheme.{u}}

/-- Two morphisms of modules are equal if they are equal on all sections. -/
theorem hom_ext_val_app {M N : X.Modules} {a b : M ⟶ N}
    (h : ∀ (T : X.Opens) (s : M.val.obj (op T)),
      a.val.app (op T) s = b.val.app (op T) s) :
    a = b :=
  SheafOfModules.Hom.ext (PresheafOfModules.hom_ext fun T ↦
    ModuleCat.hom_ext (LinearMap.ext fun s ↦ h T.unop s))

/-- The morphism `legComposite` on sections. -/
theorem legComposite_val_app_apply (φ : X ⟶ Z) (ψ : Z ⟶ Y)
    (g : X ⟶ Y) (hg : φ ≫ ψ = g) (M : Y.Modules) (P : Z.Modules) (N : X.Modules)
    (s : M ⟶ (Scheme.Modules.pushforward ψ).obj P)
    (t : P ⟶ (Scheme.Modules.pushforward φ).obj N) (T : Y.Opens)
    (a : M.val.obj (op T)) :
    (legComposite φ ψ g hg M P N s t).val.app (op T) a =
      ((Scheme.Modules.pushforwardCongr hg).hom.app N).val.app (op T)
        (t.val.app (op (ψ ⁻¹ᵁ T)) (s.val.app (op T) a)) := rfl

/-- If `p ≫ ι = 𝟙`, then `ι(p(y)) = y` for every point `y`. -/
private theorem base_apply_of_comp_eq_id {p : X ⟶ Z} {ι : Z ⟶ X} (h : p ≫ ι = 𝟙 X) (y : X) :
    ι.base (p.base y) = y := by
  simpa using congrArg (fun f : X ⟶ X ↦ f.base y) h

end Generic

/-! ### The adjoint morphism at a point -/

section Graded

universe w w'

variable {R₁ R₂ : Type u} {σ : Type w} {τ : Type w'}
  [CommRing R₁] [CommRing R₂] [SetLike σ R₁] [AddSubgroupClass σ R₁]
  [SetLike τ R₂] [AddSubgroupClass τ R₂]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]
  (ψ : 𝒜 →+*ᵍ ℬ)
  (p : AlgebraicGeometry.Proj ℬ ⟶ (mapDomain 𝒜 ℬ ψ).toScheme)
  (g : AlgebraicGeometry.Proj ℬ ⟶ AlgebraicGeometry.Proj 𝒜)
  (hg : p ≫ mapHom 𝒜 ℬ ψ = g)
  (hpi : p ≫ (mapDomain 𝒜 ℬ ψ).ι = 𝟙 (AlgebraicGeometry.Proj ℬ))

omit [AddSubgroupClass σ R₁] [GradedRing 𝒜] in
include hpi in
/-- If the inclusion of the domain of definition of `Proj ℬ ⇢ Proj 𝒜` has a section, the domain is
`Proj ℬ`. -/
theorem mem_mapDomain_of_section (y : AlgebraicGeometry.Proj ℬ) :
    y ∈ mapDomain 𝒜 ℬ ψ := by
  have hy := base_apply_of_comp_eq_id hpi y
  exact hy ▸ (p.base y).2

include hg hpi in
/-- If the inclusion of the domain of definition of `Proj ℬ ⇢ Proj 𝒜` has a section `p`, the image
of a point is its image under the composite `g` of `p` with the morphism to `Proj 𝒜`. -/
theorem basePoint_of_section (y : AlgebraicGeometry.Proj ℬ)
    (hm : y ∈ mapDomain 𝒜 ℬ ψ) :
    basePoint 𝒜 ℬ ψ ⟨y, hm⟩ = g.base y := by
  have hy := base_apply_of_comp_eq_id hpi y
  have h1 : (⟨y, hm⟩ : (mapDomain 𝒜 ℬ ψ).toScheme) = p.base y := Subtype.ext hy.symm
  rw [← hg]
  exact (congrArg (mapHom 𝒜 ℬ ψ).base h1).trans (Scheme.Hom.comp_apply p (mapHom 𝒜 ℬ ψ) y).symm

variable (n : ℤ)

include hg hpi in
/-- The value of `twistTranspose` of a section `a` at a point `y` is the image of the value of `a`
at the image of `y` under the homomorphism of the homogeneous fractions. -/
theorem twistTranspose_app_val
    (T : (AlgebraicGeometry.Proj 𝒜).Opens)
    (a : (twistingSheaf 𝒜 n).val.obj (op T))
    (y : ↥(g ⁻¹ᵁ T)) (hm : (y.1 : AlgebraicGeometry.Proj ℬ) ∈ mapDomain 𝒜 ℬ ψ)
    (hbp : basePoint 𝒜 ℬ ψ ⟨y.1, hm⟩ ∈ T) :
    ((twistTranspose p (mapHom 𝒜 ℬ ψ) (mapDomain 𝒜 ℬ ψ).ι g hg hpi
            (twistingSheaf 𝒜 n) (twistingSheaf ℬ n) (twistMap 𝒜 ℬ ψ n)).val.app (op T) a).1 y =
      twistFibreMap 𝒜 ℬ ψ ⟨y.1, hm⟩ (a.1 ⟨basePoint 𝒜 ℬ ψ ⟨y.1, hm⟩, hbp⟩) := by
  have hstep : (twistTranspose p (mapHom 𝒜 ℬ ψ) (mapDomain 𝒜 ℬ ψ).ι g hg hpi
        (twistingSheaf 𝒜 n) (twistingSheaf ℬ n) (twistMap 𝒜 ℬ ψ n)).val.app (op T) a =
      ((Scheme.Modules.pushforwardCongr hg).hom.app (twistingSheaf ℬ n)).val.app (op T)
        ((twistingSheaf ℬ n).val.map
          (eqToHom (preimage_eq_image p (mapDomain 𝒜 ℬ ψ).ι hpi
            (mapHom 𝒜 ℬ ψ ⁻¹ᵁ T))).op
          ((twistPushforwardMap 𝒜 ℬ ψ n).val.app (op T) a)) := by
    rw [twistTranspose_eq]
    refine Eq.trans (legComposite_val_app_apply p (mapHom 𝒜 ℬ ψ) g hg
      (twistingSheaf 𝒜 n)
      ((Scheme.Modules.restrictFunctor (mapDomain 𝒜 ℬ ψ).ι).obj (twistingSheaf ℬ n))
      (twistingSheaf ℬ n) (twistPushforwardMap 𝒜 ℬ ψ n)
      (twistTrivialisation p (mapDomain 𝒜 ℬ ψ).ι hpi (twistingSheaf ℬ n)) T a) ?_
    exact congrArg _ (twistTrivialisation_val_app_apply p (mapDomain 𝒜 ℬ ψ).ι hpi
      (twistingSheaf ℬ n) (mapHom 𝒜 ℬ ψ ⁻¹ᵁ T) _)
  refine Eq.trans (congrArg (fun z :
      ((Scheme.Modules.pushforward g).obj (twistingSheaf ℬ n)).val.obj (op T) ↦
    Subtype.val z y) hstep) ?_
  rfl

end Graded

/-! ### The homomorphisms of homogeneous fractions -/

section Fibre

universe w w' w''

variable {R₁ R₂ R₃ : Type u} {σ : Type w} {τ : Type w'} {υ : Type w''}
  [CommRing R₁] [CommRing R₂] [CommRing R₃]
  [SetLike σ R₁] [AddSubgroupClass σ R₁] [SetLike τ R₂] [AddSubgroupClass τ R₂]
  [SetLike υ R₃] [AddSubgroupClass υ R₃]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) (𝒞 : ℕ → υ) [GradedRing 𝒜] [GradedRing ℬ] [GradedRing 𝒞]

/-- For `ξ = χ ∘ φ`, the homomorphism of homogeneous fractions for `ξ` is the composite of those for
`φ` and `χ`. -/
theorem fibreMap_comp_apply_of (φ : 𝒜 →+*ᵍ ℬ) (χ : ℬ →+*ᵍ 𝒞) (ξ : 𝒜 →+*ᵍ 𝒞)
    (hξ : ξ = χ.comp φ) (n : ℤ) (x x' : ProjectiveSpectrum 𝒜) (y : ProjectiveSpectrum ℬ)
    (z : ProjectiveSpectrum 𝒞) (hxx' : x = x')
    (hxy : x.asHomogeneousIdeal = HomogeneousIdeal.comap φ y.asHomogeneousIdeal)
    (hxy' : x'.asHomogeneousIdeal = HomogeneousIdeal.comap φ y.asHomogeneousIdeal)
    (hyz : y.asHomogeneousIdeal = HomogeneousIdeal.comap χ z.asHomogeneousIdeal)
    (hxz : x.asHomogeneousIdeal = HomogeneousIdeal.comap ξ z.asHomogeneousIdeal)
    {T : (AlgebraicGeometry.Proj 𝒜).Opens} (a : (twistingSheaf 𝒜 n).val.obj (op T))
    (hx : x ∈ T) (hx' : x' ∈ T) :
    fibreMap 𝒜 𝒞 ξ x z hxz (a.1 ⟨x, hx⟩) =
      fibreMap ℬ 𝒞 χ y z hyz (fibreMap 𝒜 ℬ φ x' y hxy' (a.1 ⟨x', hx'⟩)) := by
  subst hξ
  exact ProjTwistCompTwistMap.fibreMap_comp_apply 𝒜 ℬ 𝒞 φ χ n x x' y z hxx' hxy hxy' hyz hxz
    a hx hx'

end Fibre

/-! ### The cocycle condition for homomorphisms of graded rings -/

section GradedCocycle

universe w w' w''

variable {R₁ R₂ R₃ : Type u} {σ : Type w} {τ : Type w'} {υ : Type w''}
  [CommRing R₁] [CommRing R₂] [CommRing R₃]
  [SetLike σ R₁] [AddSubgroupClass σ R₁] [SetLike τ R₂] [AddSubgroupClass τ R₂]
  [SetLike υ R₃] [AddSubgroupClass υ R₃]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) (𝒞 : ℕ → υ) [GradedRing 𝒜] [GradedRing ℬ] [GradedRing 𝒞]
  (φ : 𝒜 →+*ᵍ ℬ) (χ : ℬ →+*ᵍ 𝒞) (ξ : 𝒜 →+*ᵍ 𝒞) (hξ : ξ = χ.comp φ)
  (pφ : AlgebraicGeometry.Proj ℬ ⟶ (mapDomain 𝒜 ℬ φ).toScheme)
  (pχ : AlgebraicGeometry.Proj 𝒞 ⟶ (mapDomain ℬ 𝒞 χ).toScheme)
  (pξ : AlgebraicGeometry.Proj 𝒞 ⟶ (mapDomain 𝒜 𝒞 ξ).toScheme)
  (gφ : AlgebraicGeometry.Proj ℬ ⟶ AlgebraicGeometry.Proj 𝒜)
  (gχ : AlgebraicGeometry.Proj 𝒞 ⟶ AlgebraicGeometry.Proj ℬ)
  (gξ : AlgebraicGeometry.Proj 𝒞 ⟶ AlgebraicGeometry.Proj 𝒜)
  (hgφ : pφ ≫ mapHom 𝒜 ℬ φ = gφ) (hgχ : pχ ≫ mapHom ℬ 𝒞 χ = gχ)
  (hgξ : pξ ≫ mapHom 𝒜 𝒞 ξ = gξ)
  (hpiφ : pφ ≫ (mapDomain 𝒜 ℬ φ).ι = 𝟙 (AlgebraicGeometry.Proj ℬ))
  (hpiχ : pχ ≫ (mapDomain ℬ 𝒞 χ).ι = 𝟙 (AlgebraicGeometry.Proj 𝒞))
  (hpiξ : pξ ≫ (mapDomain 𝒜 𝒞 ξ).ι = 𝟙 (AlgebraicGeometry.Proj 𝒞))
  (hcomp : gχ ≫ gφ = gξ) (n : ℤ)

include hgφ hgχ hgξ hpiφ hpiχ hpiξ hcomp in
/-- The image in `Proj 𝒜` of a point of `Proj 𝒞` is the image of its image in `Proj ℬ`. -/
private theorem basePoint_eq_basePoint_basePoint (y : AlgebraicGeometry.Proj 𝒞)
    (hmχ : y ∈ mapDomain ℬ 𝒞 χ) (hmξ : y ∈ mapDomain 𝒜 𝒞 ξ)
    (hmφ : basePoint ℬ 𝒞 χ ⟨y, hmχ⟩ ∈ mapDomain 𝒜 ℬ φ) :
    basePoint 𝒜 𝒞 ξ ⟨y, hmξ⟩ = basePoint 𝒜 ℬ φ ⟨basePoint ℬ 𝒞 χ ⟨y, hmχ⟩, hmφ⟩ := by
  refine (basePoint_of_section 𝒜 𝒞 ξ pξ gξ hgξ hpiξ y hmξ).trans ?_
  refine Eq.trans ?_ (basePoint_of_section 𝒜 ℬ φ pφ gφ hgφ hpiφ _ hmφ).symm
  rw [basePoint_of_section ℬ 𝒞 χ pχ gχ hgχ hpiχ, ← hcomp]
  exact Scheme.Hom.comp_apply gχ gφ y

include hξ hgφ hgχ hgξ hpiφ hpiχ hpiξ hcomp in
/-- For homomorphisms of graded rings with `ξ = χ ∘ φ` which define morphisms on all of `Proj`, the
adjoints of the isomorphisms of the twists satisfy the cocycle condition. -/
theorem twistTranspose_comp :
    legComposite gχ gφ gξ hcomp (twistingSheaf 𝒜 n) (twistingSheaf ℬ n) (twistingSheaf 𝒞 n)
        (twistTranspose pφ (mapHom 𝒜 ℬ φ) (mapDomain 𝒜 ℬ φ).ι gφ hgφ hpiφ
          (twistingSheaf 𝒜 n) (twistingSheaf ℬ n) (twistMap 𝒜 ℬ φ n))
        (twistTranspose pχ (mapHom ℬ 𝒞 χ) (mapDomain ℬ 𝒞 χ).ι gχ hgχ hpiχ
          (twistingSheaf ℬ n) (twistingSheaf 𝒞 n) (twistMap ℬ 𝒞 χ n)) =
      twistTranspose pξ (mapHom 𝒜 𝒞 ξ) (mapDomain 𝒜 𝒞 ξ).ι gξ hgξ hpiξ
        (twistingSheaf 𝒜 n) (twistingSheaf 𝒞 n) (twistMap 𝒜 𝒞 ξ n) := by
  refine hom_ext_val_app fun T a ↦ ?_
  refine Subtype.ext (funext fun y ↦ ?_)
  have hmχ := mem_mapDomain_of_section ℬ 𝒞 χ pχ hpiχ y.1
  have hmξ := mem_mapDomain_of_section 𝒜 𝒞 ξ pξ hpiξ y.1
  have hmφ := mem_mapDomain_of_section 𝒜 ℬ φ pφ hpiφ (basePoint ℬ 𝒞 χ ⟨y.1, hmχ⟩)
  have hpt := basePoint_eq_basePoint_basePoint 𝒜 ℬ 𝒞 φ χ ξ pφ pχ pξ gφ gχ gξ hgφ hgχ hgξ hpiφ hpiχ
    hpiξ hcomp y.1 hmχ hmξ hmφ
  -- the memberships in the opens
  have hbpξ : basePoint 𝒜 𝒞 ξ ⟨y.1, hmξ⟩ ∈ T :=
    basePoint_of_section 𝒜 𝒞 ξ pξ gξ hgξ hpiξ y.1 hmξ ▸ y.2
  have hbpφ : basePoint 𝒜 ℬ φ ⟨basePoint ℬ 𝒞 χ ⟨y.1, hmχ⟩, hmφ⟩ ∈ T := hpt ▸ hbpξ
  have hbpχ : basePoint ℬ 𝒞 χ ⟨y.1, hmχ⟩ ∈ gφ ⁻¹ᵁ T := by
    rwa [basePoint_of_section 𝒜 ℬ φ pφ gφ hgφ hpiφ _ hmφ] at hbpφ
  have hyin : (y.1 : AlgebraicGeometry.Proj 𝒞) ∈ gχ ⁻¹ᵁ (gφ ⁻¹ᵁ T) := by
    rw [← Scheme.Hom.comp_preimage, hcomp]
    exact y.2
  refine Eq.trans (congrArg (fun z :
      ((Scheme.Modules.pushforward gξ).obj (twistingSheaf 𝒞 n)).val.obj (op T) ↦ Subtype.val z y)
    (legComposite_val_app_apply gχ gφ gξ hcomp _ _ _ _ _ T a)) ?_
  refine Eq.trans (twistTranspose_app_val ℬ 𝒞 χ pχ gχ hgχ hpiχ n (gφ ⁻¹ᵁ T) _ ⟨y.1, hyin⟩ hmχ
    hbpχ) ?_
  refine Eq.trans (congrArg (twistFibreMap ℬ 𝒞 χ ⟨y.1, hmχ⟩) (twistTranspose_app_val 𝒜 ℬ φ pφ gφ
    hgφ hpiφ n T a ⟨basePoint ℬ 𝒞 χ ⟨y.1, hmχ⟩, hbpχ⟩ hmφ hbpφ)) ?_
  refine Eq.trans ?_ (twistTranspose_app_val 𝒜 𝒞 ξ pξ gξ hgξ hpiξ n T a y hmξ hbpξ).symm
  have hφ := basePoint_asHomogeneousIdeal 𝒜 ℬ φ ⟨basePoint ℬ 𝒞 χ ⟨y.1, hmχ⟩, hmφ⟩
  exact (fibreMap_comp_apply_of 𝒜 ℬ 𝒞 φ χ ξ hξ n _ _ _ y.1 hpt (hpt ▸ hφ) hφ
    (basePoint_asHomogeneousIdeal ℬ 𝒞 χ ⟨y.1, hmχ⟩)
    (basePoint_asHomogeneousIdeal 𝒜 𝒞 ξ ⟨y.1, hmξ⟩) a hbpξ hbpφ).symm

end GradedCocycle

/-! ### The restriction maps -/

section Res

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S)

/-- For opens `W ⊆ W' ⊆ U`, the restriction `A(U) ⟶ A(W)` is the composite of the restrictions
through `A(W')`. -/
theorem res_eq_comp {W W' U : S.Opens} (hWW' : W ≤ W') (hW'U : W' ≤ U) (hWU : W ≤ U) :
    A.res hWU = (A.res hWW').comp (A.res hW'U) := by
  refine GradedRingHom.ext fun x ↦ ?_
  have h : A.resRingHom hWU = (A.resRingHom hWW').comp (A.resRingHom hW'U) :=
    A.resRingHom_comp hWW' hW'U
  exact congrArg (fun f : A.sectionRing U →+* A.sectionRing W ↦ f x) h

end Res

/-! ### The relative `Proj` -/

section Instance

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) (n : ℤ) (W W' U : S.Opens)
  (hWW' : W ≤ W') (hW'U : W' ≤ U) (hWU : W ≤ U) (hW : IsAffineOpen W) (hW' : IsAffineOpen W')
  (hU : IsAffineOpen U)

/-- For affine opens `W ⊆ W' ⊆ U`, the adjoints of the isomorphisms of the twists satisfy the
cocycle condition. -/
theorem transposed_cocycle :
    legComposite (projInclusionMap A W W' hWW' hW hW')
        (projInclusionMap A W' U hW'U hW' hU) (projInclusionMap A W U hWU hW hU)
        (RelativeProjTwistGlue.projInclusionMap_comp A W W' U hWW' hW'U hW hW' hU)
        (twistingSheaf (A.grading U) n) (twistingSheaf (A.grading W') n)
        (twistingSheaf (A.grading W) n)
        (twistTranspose (projInclusionTopSection A W' U hW'U hW' hU)
          (projMapData (A.grading U) (A.grading W') (A.res hW'U)).hom
          (mapDomain (A.grading U) (A.grading W') (A.res hW'U)).ι
          (projInclusionMap A W' U hW'U hW' hU)
          (projInclusionMap_eq_comp A W' U hW'U hW' hU)
          (projInclusionTopSection_ι A W' U hW'U hW' hU)
          (twistingSheaf (A.grading U) n) (twistingSheaf (A.grading W') n)
          ((projMapData (A.grading U) (A.grading W') (A.res hW'U)).twistMap n))
        (twistTranspose (projInclusionTopSection A W W' hWW' hW hW')
          (projMapData (A.grading W') (A.grading W) (A.res hWW')).hom
          (mapDomain (A.grading W') (A.grading W) (A.res hWW')).ι
          (projInclusionMap A W W' hWW' hW hW')
          (projInclusionMap_eq_comp A W W' hWW' hW hW')
          (projInclusionTopSection_ι A W W' hWW' hW hW')
          (twistingSheaf (A.grading W') n) (twistingSheaf (A.grading W) n)
          ((projMapData (A.grading W') (A.grading W) (A.res hWW')).twistMap n)) =
      twistTranspose (projInclusionTopSection A W U hWU hW hU)
        (projMapData (A.grading U) (A.grading W) (A.res hWU)).hom
        (mapDomain (A.grading U) (A.grading W) (A.res hWU)).ι
        (projInclusionMap A W U hWU hW hU) (projInclusionMap_eq_comp A W U hWU hW hU)
        (projInclusionTopSection_ι A W U hWU hW hU)
        (twistingSheaf (A.grading U) n) (twistingSheaf (A.grading W) n)
        ((projMapData (A.grading U) (A.grading W) (A.res hWU)).twistMap n) :=
  twistTranspose_comp (A.grading U) (A.grading W') (A.grading W)
    (A.res hW'U) (A.res hWW') (A.res hWU) (res_eq_comp A hWW' hW'U hWU)
    (projInclusionTopSection A W' U hW'U hW' hU)
    (projInclusionTopSection A W W' hWW' hW hW')
    (projInclusionTopSection A W U hWU hW hU)
    (projInclusionMap A W' U hW'U hW' hU)
    (projInclusionMap A W W' hWW' hW hW')
    (projInclusionMap A W U hWU hW hU)
    (projInclusionMap_eq_comp A W' U hW'U hW' hU)
    (projInclusionMap_eq_comp A W W' hWW' hW hW')
    (projInclusionMap_eq_comp A W U hWU hW hU)
    (projInclusionTopSection_ι A W' U hW'U hW' hU)
    (projInclusionTopSection_ι A W W' hWW' hW hW')
    (projInclusionTopSection_ι A W U hWU hW hU)
    (RelativeProjTwistGlue.projInclusionMap_comp A W W' U hWW' hW'U hW hW' hU) n

/-- For affine opens `W ⊆ W' ⊆ U`, the isomorphisms of the twists satisfy the cocycle condition
[Stacks, Tag 01MZ]. -/
theorem isCocycle :
    (Scheme.Modules.pullbackCongr
            (RelativeProjTwistGlue.projInclusionMap_comp
              A W W' U hWW' hW'U hW hW' hU)).inv.app
          (twistingSheaf (A.grading U) n) ≫
        (Scheme.Modules.pullbackComp (projInclusionMap A W W' hWW' hW hW')
            (projInclusionMap A W' U hW'U hW' hU)).inv.app
          (twistingSheaf (A.grading U) n) ≫
        (Scheme.Modules.pullback (projInclusionMap A W W' hWW' hW hW')).map
          (ProjInclusionTwist.projInclusionTwistIso A W' U hW'U hW' hU n).hom ≫
        (ProjInclusionTwist.projInclusionTwistIso A W W' hWW' hW hW' n).hom =
      (ProjInclusionTwist.projInclusionTwistIso A W U hWU hW hU n).hom :=
  isCocycle_of_transpose A n W W' U hWW' hW'U hWU hW hW' hU
    (transposed_cocycle A n W W' U hWW' hW'U hWU hW hW' hU)

/-- For affine opens `W ⊆ W' ⊆ U`, the morphisms between the direct images of the twists on the
relative `Proj` satisfy the cocycle condition. -/
theorem pushNested_comp :
    ChartTransRelativeProj.pushNested A W' U hW'U hW' hU n ≫
        ChartTransRelativeProj.pushNested A W W' hWW' hW hW' n =
      ChartTransRelativeProj.pushNested A W U hWU hW hU n :=
  ChartTransRelativeProj.pushNested_comp_of A n W W' U hWW' hW'U hWU hW hW' hU
    (isCocycle A n W W' U hWW' hW'U hWU hW hW' hU)

/-- For affine opens `W ⊆ W' ⊆ U` of the base, the isomorphism of the twists on `Proj A(U)` and
`Proj A(W)` is the composite of those for `W' ⊆ U` and `W ⊆ W'`, on sections over every open which
lies over `W`. -/
theorem isComposite_cmpNested (V : (relativeProj A).scheme.Opens)
    (hV : V ≤ (relativeProj A).toBase ⁻¹ᵁ W) (hV' : V ≤ (relativeProj A).toBase ⁻¹ᵁ W') :
    ChartTransRelativeProj.IsComposite
      (ChartTransRelativeProj.cmpNested A W' U hW'U hW' hU n)
      (ChartTransRelativeProj.cmpNested A W W' hWW' hW hW' n)
      (ChartTransRelativeProj.cmpNested A W U hWU hW hU n) V hV hV' :=
  ChartTransRelativeProj.isComposite_cmpNested_of_pushNested_comp A n W W' U hWW' hW'U hWU hW hW' hU
    (pushNested_comp A n W W' U hWW' hW'U hWU hW hW' hU) V hV hV'

end Instance

end DCAG.AlgebraicGeometry.ProjTwistCocycle

end
