/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/ModuleGlueOverlapCocycle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.ModuleGlueOfOverlapIso

/-!
# The cocycle condition of a gluing datum of modules over the triple overlaps

The map of sections over `V'` of a morphism of the restrictions to `W` depends only on its
restriction to an open `V` with `V' ≤ V ≤ W`.  So the cocycle condition on sections, for
isomorphisms of modules over the pairwise overlaps of a family of open immersions, follows from an
equality of morphisms of sheaves over the triple overlaps.

## Main definitions

* `DCAG.SheafOfModules.chartTripleOverlap`: the overlap of the images of three members.
* `DCAG.SheafOfModules.ModulesGlueData.ofOverlapIsoOfCocycle`: the gluing datum of a family of
  isomorphisms over the pairwise overlaps whose restrictions to the triple overlaps compose.

## Main results

* `AlgebraicGeometry.localApp_restrictLocal_le`: the maps of sections of a morphism of restrictions
  and of its restriction to a smaller open agree.
* `AlgebraicGeometry.localApp_comp_of_restrictLocal_comp`: maps of sections of morphisms over three
  opens compose if the restrictions of the morphisms to a common open compose.

## References

* [Stacks Project, Tag 00AM](https://stacks.math.columbia.edu/tag/00AM)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}} {A B C : X.Modules}

/-- For `V' ≤ V ≤ W`, the map of sections over `V'` of a morphism of the restrictions to `W` is
that of its restriction to `V`. -/
lemma localApp_restrictLocal_le {V' V W : X.Opens}
    (φ : Scheme.Modules.restrict A W.ι ⟶ Scheme.Modules.restrict B W.ι) (hV : V ≤ W)
    (hV' : V' ≤ V) :
    localApp φ V' (hV'.trans hV) = localApp (restrictLocal φ hV) V' hV' := by
  have himg : W.ι ''ᵁ (X.homOfLE hV ''ᵁ (V.ι ⁻¹ᵁ V')) = V.ι ''ᵁ (V.ι ⁻¹ᵁ V') := by
    rw [← Scheme.Hom.comp_image]
    simp only [Scheme.homOfLE_ι]
  rw [localApp, localApp, restrictLocal_app φ hV (V.ι ⁻¹ᵁ V') (eqToHom himg).op
    (eqToHom himg.symm).op]
  have hU : W.ι ⁻¹ᵁ V' = X.homOfLE hV ''ᵁ (V.ι ⁻¹ᵁ V') :=
    Scheme.Hom.image_injective W.ι (by
      change W.ι ''ᵁ (W.ι ⁻¹ᵁ V') = W.ι ''ᵁ (X.homOfLE hV ''ᵁ (V.ι ⁻¹ᵁ V'))
      rw [himg, AlgebraicGeometry.Scheme.Opens.image_preimage_ι (hV'.trans hV),
        AlgebraicGeometry.Scheme.Opens.image_preimage_ι hV'])
  exact (conj_app_eq₃ φ (homOfLE (le_of_eq hU)) _ _ _ _ _ _).symm

/-- For `V' ≤ V ≤ W`, `localAppFun` over `V'` of a morphism of the restrictions to `W` is that of
its restriction to `V`. -/
lemma localAppFun_restrictLocal_le {V' V W : X.Opens}
    (φ : Scheme.Modules.restrict A W.ι ⟶ Scheme.Modules.restrict B W.ι) (hV : V ≤ W)
    (hV' : V' ≤ V) (s : ToType (A.val.obj (op V'))) :
    localAppFun φ V' (hV'.trans hV) s = localAppFun (restrictLocal φ hV) V' hV' s :=
  ConcreteCategory.congr_hom (localApp_restrictLocal_le φ hV hV') s

/-- Let `φ`, `ψ` and `χ` be morphisms of the restrictions to opens `W₁`, `W₂` and `W₃` which
contain an open `W`. If their restrictions to `W` compose, so do their maps of sections over
every `V ≤ W`. -/
lemma localApp_comp_of_restrictLocal_comp {V W W₁ W₂ W₃ : X.Opens}
    (φ : Scheme.Modules.restrict A W₁.ι ⟶ Scheme.Modules.restrict B W₁.ι)
    (ψ : Scheme.Modules.restrict B W₂.ι ⟶ Scheme.Modules.restrict C W₂.ι)
    (χ : Scheme.Modules.restrict A W₃.ι ⟶ Scheme.Modules.restrict C W₃.ι)
    (h₁ : W ≤ W₁) (h₂ : W ≤ W₂) (h₃ : W ≤ W₃)
    (hcoc : restrictLocal φ h₁ ≫ restrictLocal ψ h₂ = restrictLocal χ h₃) (hV : V ≤ W) :
    localApp φ V (hV.trans h₁) ≫ localApp ψ V (hV.trans h₂) = localApp χ V (hV.trans h₃) := by
  rw [localApp_restrictLocal_le φ h₁ hV, localApp_restrictLocal_le ψ h₂ hV,
    localApp_restrictLocal_le χ h₃ hV, ← localApp_comp, hcoc]

/-- The statement of `localApp_comp_of_restrictLocal_comp` on sections. -/
lemma localAppFun_comp_of_restrictLocal_comp {V W W₁ W₂ W₃ : X.Opens}
    (φ : Scheme.Modules.restrict A W₁.ι ⟶ Scheme.Modules.restrict B W₁.ι)
    (ψ : Scheme.Modules.restrict B W₂.ι ⟶ Scheme.Modules.restrict C W₂.ι)
    (χ : Scheme.Modules.restrict A W₃.ι ⟶ Scheme.Modules.restrict C W₃.ι)
    (h₁ : W ≤ W₁) (h₂ : W ≤ W₂) (h₃ : W ≤ W₃)
    (hcoc : restrictLocal φ h₁ ≫ restrictLocal ψ h₂ = restrictLocal χ h₃) (hV : V ≤ W)
    (s : ToType (A.val.obj (op V))) :
    localAppFun ψ V (hV.trans h₂) (localAppFun φ V (hV.trans h₁) s) =
      localAppFun χ V (hV.trans h₃) s :=
  congrFun (congrArg (fun g ↦ (ConcreteCategory.hom g : _ → _))
    (localApp_comp_of_restrictLocal_comp φ ψ χ h₁ h₂ h₃ hcoc hV)) s

/-- The restriction to a smaller open of the identity is the identity. -/
@[simp]
theorem restrictLocal_id {V W : X.Opens} (hV : V ≤ W) :
    restrictLocal (𝟙 (Scheme.Modules.restrict A W.ι)) hV = 𝟙 _ := by
  simp [restrictLocal]

end AlgebraicGeometry

namespace DCAG.SheafOfModules

variable {S : Scheme.{u}} {ι : Type u} {Y : ι → Scheme.{u}} (f : ∀ i, Y i ⟶ S)
  [∀ i, IsOpenImmersion (f i)]

/-- The overlap of the images of the `i`-th, the `j`-th and the `k`-th member, as an open of the
base. -/
abbrev chartTripleOverlap (i j k : ι) : S.Opens := chartOverlap f i j ⊓ (f k).opensRange

/-- The triple overlap is contained in the overlap of the first two images. -/
lemma chartTripleOverlap_le_fst (i j k : ι) :
    chartTripleOverlap f i j k ≤ chartOverlap f i j := inf_le_left

/-- The triple overlap is contained in the overlap of the last two images. -/
lemma chartTripleOverlap_le_snd (i j k : ι) :
    chartTripleOverlap f i j k ≤ chartOverlap f j k :=
  le_inf (inf_le_left.trans inf_le_right) inf_le_right

/-- The triple overlap is contained in the overlap of the first and the last image. -/
lemma chartTripleOverlap_le_out (i j k : ι) :
    chartTripleOverlap f i j k ≤ chartOverlap f i k :=
  le_inf (inf_le_left.trans inf_le_left) inf_le_right

variable (mod : ∀ i, (Y i).Modules)

namespace ModulesGlueData

/-- The cocycle condition on sections follows from the equality of the morphisms over the triple
overlaps. -/
theorem ofOverlapIso_cocycle_of_restrictLocal
    (e : ∀ i j : ι, Scheme.Modules.restrict (pushforwardChart f mod i) (chartOverlap f i j).ι ≅
      Scheme.Modules.restrict (pushforwardChart f mod j) (chartOverlap f i j).ι)
    (hcoc : ∀ i j k : ι,
      restrictLocal (e i j).hom (chartTripleOverlap_le_fst f i j k) ≫
          restrictLocal (e j k).hom (chartTripleOverlap_le_snd f i j k) =
        restrictLocal (e i k).hom (chartTripleOverlap_le_out f i j k))
    (i j k : ι) (V : S.Opens) (hi : V ≤ (f i).opensRange) (hj : V ≤ (f j).opensRange)
    (hk : V ≤ (f k).opensRange) (s : ToType (openSections (f i) (mod i) V)) :
    localAppFun (e j k).hom V (le_inf hj hk) (localAppFun (e i j).hom V (le_inf hi hj) s) =
      localAppFun (e i k).hom V (le_inf hi hk) s :=
  localAppFun_comp_of_restrictLocal_comp (e i j).hom (e j k).hom (e i k).hom
    (chartTripleOverlap_le_fst f i j k) (chartTripleOverlap_le_snd f i j k)
    (chartTripleOverlap_le_out f i j k) (hcoc i j k) (le_inf (le_inf hi hj) hk) s

/-- The gluing datum given by isomorphisms of the pushforwards of the modules `mod i` over the
pairwise overlaps whose restrictions to the triple overlaps compose. -/
def ofOverlapIsoOfCocycle
    (e : ∀ i j : ι, Scheme.Modules.restrict (pushforwardChart f mod i) (chartOverlap f i j).ι ≅
      Scheme.Modules.restrict (pushforwardChart f mod j) (chartOverlap f i j).ι)
    (hcoc : ∀ i j k : ι,
      restrictLocal (e i j).hom (chartTripleOverlap_le_fst f i j k) ≫
          restrictLocal (e j k).hom (chartTripleOverlap_le_snd f i j k) =
        restrictLocal (e i k).hom (chartTripleOverlap_le_out f i j k)) :
    ModulesGlueData S f :=
  ofOverlapIso f mod e (ofOverlapIso_cocycle_of_restrictLocal f mod e hcoc)

/-- The modules of `ofOverlapIsoOfCocycle` are the given ones. -/
@[simp] theorem ofOverlapIsoOfCocycle_mod
    (e : ∀ i j : ι, Scheme.Modules.restrict (pushforwardChart f mod i) (chartOverlap f i j).ι ≅
      Scheme.Modules.restrict (pushforwardChart f mod j) (chartOverlap f i j).ι)
    (hcoc : ∀ i j k : ι,
      restrictLocal (e i j).hom (chartTripleOverlap_le_fst f i j k) ≫
          restrictLocal (e j k).hom (chartTripleOverlap_le_snd f i j k) =
        restrictLocal (e i k).hom (chartTripleOverlap_le_out f i j k)) :
    (ofOverlapIsoOfCocycle f mod e hcoc).mod = mod := rfl

/-- The transitions of `ofOverlapIsoOfCocycle` are the maps of sections of the given
isomorphisms. -/
theorem ofOverlapIsoOfCocycle_trans
    (e : ∀ i j : ι, Scheme.Modules.restrict (pushforwardChart f mod i) (chartOverlap f i j).ι ≅
      Scheme.Modules.restrict (pushforwardChart f mod j) (chartOverlap f i j).ι)
    (hcoc : ∀ i j k : ι,
      restrictLocal (e i j).hom (chartTripleOverlap_le_fst f i j k) ≫
          restrictLocal (e j k).hom (chartTripleOverlap_le_snd f i j k) =
        restrictLocal (e i k).hom (chartTripleOverlap_le_out f i j k))
    (i j : ι) {V : S.Opens} (hi : V ≤ (f i).opensRange) (hj : V ≤ (f j).opensRange)
    (s : ToType (openSections (f i) (mod i) V)) :
    (ofOverlapIsoOfCocycle f mod e hcoc).trans i j hi hj s =
      localAppFun (e i j).hom V (le_inf hi hj) s := rfl

end ModulesGlueData

end DCAG.SheafOfModules

end
