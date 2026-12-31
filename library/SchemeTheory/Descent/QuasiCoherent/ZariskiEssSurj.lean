/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/QuasiCoherent/ZariskiEssSurj.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import SchemeTheory.Descent.QuasiCoherent.Zariski
public import SchemeTheory.Descent.QuasiCoherent.ZariskiGluing

/-!
# Gluing sheaves of modules along an open covering

A descent datum for sheaves of modules relative to a family of open immersions whose images cover a
scheme `S` comes from a sheaf of modules on `S`: its sections over `V` are the families of sections
of the members over the preimages of `V` that agree on the overlaps after the transitions.  Hence
quasi-coherent descent data for such a family are effective.

## Main definitions

* `DCAG.Descent.pushUnit`: the comparison `g_* A ⟶ (h ≫ g)_* h^* A`.
* `DCAG.Descent.glueMatched`: the sheaf of modules of matched families of sections.
* `DCAG.Descent.glueModule`: the sheaf of modules glued from a descent datum.

## Main results

* `DCAG.Descent.essSurj_toDescentData_opens`: descent data for the inclusions of open subschemes
  come from sheaves of modules.
* `DCAG.Descent.essSurj_toDescentData_zariski`: the same for open immersions that cover the scheme.
* `DCAG.Descent.isEffective_zariski`, `DCAG.Descent.isEffective_openCover`: quasi-coherent descent
  data are effective.

## References

* [Stacks Project, Tag 00AK](https://stacks.math.columbia.edu/tag/00AK)
* [Stacks Project, Tag 023E](https://stacks.math.columbia.edu/tag/023E)
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Bicategory Opposite TopologicalSpace

universe w v₂ u₂ v u

namespace DCAG.Descent

open Scheme.Modules Pseudofunctor.LocallyDiscreteOpToCat

variable {S Z Z' Z'' : Scheme.{u}}

/-! ### The pushforward of a unit -/

/-- The comparison `g_* A ⟶ g'_* h^* A` for a factorization `h ≫ g = g'`: the pushforward along
`g` of the unit `A ⟶ h_* h^* A`. -/
def pushUnit (g : Z ⟶ S) (h : Z' ⟶ Z) (g' : Z' ⟶ S) (hg : h ≫ g = g') :
    pushforward g ⟶ pullback h ⋙ pushforward g' where
  app A := (pushforward g).map ((pullbackPushforwardAdjunction h).unit.app A) ≫
    (pushforwardComp h g).hom.app _ ≫ (pushforwardCongr hg).hom.app _
  naturality A B φ := by
    dsimp
    simp only [Category.assoc]
    rw [← NatTrans.naturality ((pushforwardCongr hg).hom) ((pullback h).map φ),
      ← NatTrans.naturality_assoc ((pushforwardComp h g).hom) ((pullback h).map φ)]
    simp only [Functor.comp_map, ← Functor.map_comp_assoc]
    congr 2
    simp

/-- The component of `pushUnit` at a sheaf of modules `A`. -/
theorem pushUnit_app (g : Z ⟶ S) (h : Z' ⟶ Z) (g' : Z' ⟶ S) (hg : h ≫ g = g') (A : Z.Modules) :
    (pushUnit g h g' hg).app A = (pushforward g).map
      ((pullbackPushforwardAdjunction h).unit.app A) ≫
      (pushforwardComp h g).hom.app _ ≫ (pushforwardCongr hg).hom.app _ := rfl

/-- The comparison of the pushforwards along equal morphisms is the identity if the morphisms are
the same. -/
@[simp]
theorem pushforwardCongr_rfl_hom (f : Z ⟶ S) (hf : f = f) :
    (pushforwardCongr hf).hom = 𝟙 _ := by
  ext : 3
  simp

/-- The comparison of the pullbacks along equal morphisms is the identity if the morphisms are
the same. -/
@[simp]
theorem pullbackCongr_rfl_hom (f : Z ⟶ S) (hf : f = f) :
    (pullbackCongr hf).hom = 𝟙 _ := rfl

/-- The unit of the adjunction of pullback and pushforward at a composition `c ≫ h` is the
composition of the units at `h` and at `c`. -/
theorem unit_pullbackPushforwardAdjunction_comp (h : Z' ⟶ Z) (c : Z'' ⟶ Z') (A : Z.Modules) :
    (pullbackPushforwardAdjunction (c ≫ h)).unit.app A =
      (pullbackPushforwardAdjunction h).unit.app A ≫
        (pushforward h).map ((pullbackPushforwardAdjunction c).unit.app
          ((pullback h).obj A)) ≫
        (pushforwardComp c h).hom.app _ ≫
        (pushforward (c ≫ h)).map ((pullbackComp c h).hom.app A) := by
  have key := unit_conjugateEquiv (Adjunction.comp
      (pullbackPushforwardAdjunction h) (pullbackPushforwardAdjunction c))
      (pullbackPushforwardAdjunction (c ≫ h)) (pullbackComp c h).inv A
  rw [conjugateEquiv_pullbackComp_inv, CategoryTheory.Adjunction.comp_unit_app] at key
  simp only [Functor.comp_obj] at key
  conv_rhs => rw [← Category.assoc, ← Category.assoc, key]
  simp [← Functor.map_comp]

/-- The isomorphism `c^* h^* A ⟶ k^* A` for a factorization `c ≫ h = k`. -/
def pullbackCompHom (c : Z'' ⟶ Z') (h : Z' ⟶ Z) (k : Z'' ⟶ Z) (hk : c ≫ h = k)
    (A : Z.Modules) :
    (pullback c).obj ((pullback h).obj A) ⟶ (pullback k).obj A :=
  (pullbackComp c h).hom.app A ≫ (pullbackCongr hk).hom.app A

/-- The comparison `DCAG.Descent.pullbackCompHom` is an isomorphism. -/
instance (c : Z'' ⟶ Z') (h : Z' ⟶ Z) (k : Z'' ⟶ Z) (hk : c ≫ h = k) (A : Z.Modules) :
    IsIso (pullbackCompHom c h k hk A) :=
  have h₁ : IsIso ((pullbackComp c h).hom.app A) := ((pullbackComp c h).app A).isIso_hom
  have h₂ : IsIso ((pullbackCongr hk).hom.app A) := ((pullbackCongr hk).app A).isIso_hom
  @IsIso.comp_isIso _ _ _ _ _ _ _ h₁ h₂

/-- The comparison `pushUnit` is compatible with composition. -/
theorem pushUnit_comp (g : Z ⟶ S) (h : Z' ⟶ Z) (c : Z'' ⟶ Z') (g' : Z' ⟶ S) (g'' : Z'' ⟶ S)
    (k : Z'' ⟶ Z) (hg : h ≫ g = g') (hg' : c ≫ g' = g'') (hk : c ≫ h = k) (A : Z.Modules) :
    (pushUnit g k g'' (by rw [← hk, Category.assoc, hg, hg'])).app A =
      (pushUnit g h g' hg).app A ≫ (pushUnit g' c g'' hg').app ((pullback h).obj A) ≫
        (pushforward g'').map (pullbackCompHom c h k hk A) := by
  subst hk hg hg'
  rw [pushUnit_app, pushUnit_app, pushUnit_app, pullbackCompHom,
    unit_pullbackPushforwardAdjunction_comp]
  simp only [Functor.map_comp, Category.assoc]
  refine Scheme.Modules.hom_ext _ _ fun V ↦ ?_
  simp only [Functor.id_obj, pushforward_obj_obj, Scheme.Hom.comp_base, Opens.map_comp_obj,
    Functor.comp_obj, Hom.comp_app, pushforward_map_app, pushforwardComp_hom_app_app,
    pushforwardCongr_hom_app_app, Category.id_comp, pushforwardCongr_rfl_hom, NatTrans.id_app,
    pullbackCongr_rfl_hom]
  congr 1
  congr 1
  generalize_proofs e
  rw [Subsingleton.elim (eqToHom e) (𝟙 _)]
  simp

/-- The unit `M ⟶ g_* g^* M` on the sections over an open `V`. -/
def unitApp (g : Z ⟶ S) (M : S.Modules) (V : S.Opens) :
    Γ(M, V) ⟶ Γ((pullback g ⋙ pushforward g).obj M, V) :=
  ((pullbackPushforwardAdjunction g).unit.app M).app V

/-- The restriction map of a presheaf along a morphism between equal opens is an isomorphism. -/
private theorem isIso_presheaf_map_of_eq {C : Type*} [Category C] {T : TopCat}
    (F : (Opens T)ᵒᵖ ⥤ C) {U V : Opens T} (f : U ⟶ V) (e : U = V) : IsIso (F.map f.op) := by
  subst e
  rw [Subsingleton.elim f (𝟙 _), op_id, F.map_id]
  infer_instance

/-- For an open immersion `g`, the unit `M ⟶ g_* g^* M` is an isomorphism on the sections over an
open contained in the image of `g`. -/
theorem isIso_unitApp (g : Z ⟶ S) [IsOpenImmersion g] (M : S.Modules) (V : S.Opens)
    (hV : V ≤ g.opensRange) : IsIso (unitApp g M V) := by
  have hV' : g ''ᵁ (g ⁻¹ᵁ V) = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right.2 hV]
  have h₁ : IsIso (((restrictAdjunction g).unit.app M).app V) := by
    rw [restrictAdjunction_unit_app_app]
    exact isIso_presheaf_map_of_eq _ _ hV'
  have h₂ : unitApp g M V = ((restrictAdjunction g).unit.app M).app V ≫
      ((pushforward g).map ((restrictFunctorIsoPullback g).hom.app M)).app V :=
    (congrArg (fun ψ ↦ Scheme.Modules.Hom.app ψ V)
      (Adjunction.unit_leftAdjointUniq_hom_app (restrictAdjunction g)
        (pullbackPushforwardAdjunction g) M)).symm
  rw [h₂]
  infer_instance

/-- On the sections over `V`, the comparison `g_* A ⟶ (h ≫ g)_* h^* A` is the unit
`A ⟶ h_* h^* A` on the sections over the preimage of `V`. -/
theorem pushUnit_app_app (g : Z ⟶ S) (h : Z' ⟶ Z) (A : Z.Modules) (V : S.Opens) :
    ((pushUnit g h (h ≫ g) rfl).app A).app V = unitApp h A (g ⁻¹ᵁ V) := by
  simp only [pushUnit_app, unitApp, Scheme.Modules.Hom.comp_app,
    pushforward_map_app, pushforwardComp_hom_app_app, pushforwardCongr_rfl_hom, NatTrans.id_app]
  exact Category.comp_id _

/-- For an open immersion `h`, the comparison `g_* A ⟶ g'_* h^* A` is an isomorphism on the
sections over an open whose preimage under `g` is contained in the image of `h`. -/
theorem isIso_pushUnit_app_app (g : Z ⟶ S) (h : Z' ⟶ Z) [IsOpenImmersion h] (g' : Z' ⟶ S)
    (hg : h ≫ g = g') (A : Z.Modules) (V : S.Opens) (hV : g ⁻¹ᵁ V ≤ h.opensRange) :
    IsIso (((pushUnit g h g' hg).app A).app V) := by
  subst hg
  rw [pushUnit_app_app]
  exact isIso_unitApp h A _ hV

/-- The pullback along `c` of a morphism `f₁^* M₁ ⟶ f₂^* M₂`, as a morphism
`(c ≫ f₁)^* M₁ ⟶ (c ≫ f₂)^* M₂`, in terms of the comparison isomorphisms. -/
theorem pullHom_eq' {Z₁ Z₂ Y Y' : Scheme.{u}} {M₁ : Z₁.Modules} {M₂ : Z₂.Modules}
    (f₁ : Y ⟶ Z₁) (f₂ : Y ⟶ Z₂) (φ : (pullback f₁).obj M₁ ⟶ (pullback f₂).obj M₂)
    (c : Y' ⟶ Y) (gf₁ : Y' ⟶ Z₁) (gf₂ : Y' ⟶ Z₂) (h₁ : c ≫ f₁ = gf₁) (h₂ : c ≫ f₂ = gf₂) :
    pullHom (F := modulePullbackPseudofunctor) (M₁ := M₁) (M₂ := M₂) φ c gf₁ gf₂ h₁ h₂ =
      ((pullbackComp c f₁).app M₁ ≪≫ (pullbackCongr h₁).app M₁).inv ≫ (pullback c).map φ ≫
        ((pullbackComp c f₂).app M₂ ≪≫ (pullbackCongr h₂).app M₂).hom := by
  subst h₁ h₂
  rfl

/-- The comparison `c^* h^* A ⟶ k^* A` as an isomorphism. -/
theorem pullbackCompHom_eq_hom (c : Z'' ⟶ Z') (h : Z' ⟶ Z) (k : Z'' ⟶ Z) (hk : c ≫ h = k)
    (A : Z.Modules) :
    pullbackCompHom c h k hk A =
      ((pullbackComp c h).app A ≪≫ (pullbackCongr hk).app A).hom := rfl

/-- The comparisons `c^* f^* ⟶ (c ≫ f)^*` intertwine a morphism of pullbacks with its pullback
along `c`. -/
theorem pullbackCompHom_comp_pullHom {Z₁ Z₂ Y Y' : Scheme.{u}} {M₁ : Z₁.Modules} {M₂ : Z₂.Modules}
    (f₁ : Y ⟶ Z₁) (f₂ : Y ⟶ Z₂) (φ : (pullback f₁).obj M₁ ⟶ (pullback f₂).obj M₂)
    (c : Y' ⟶ Y) (gf₁ : Y' ⟶ Z₁) (gf₂ : Y' ⟶ Z₂) (h₁ : c ≫ f₁ = gf₁) (h₂ : c ≫ f₂ = gf₂)
    (ψ : (pullback gf₁).obj M₁ ⟶ (pullback gf₂).obj M₂)
    (hψ : pullHom (F := modulePullbackPseudofunctor) (M₁ := M₁) (M₂ := M₂) φ c gf₁ gf₂ h₁ h₂ =
      ψ) :
    pullbackCompHom c f₁ gf₁ h₁ M₁ ≫ ψ =
      (pullback c).map φ ≫ pullbackCompHom c f₂ gf₂ h₂ M₂ := by
  subst hψ
  rw [pullHom_eq' f₁ f₂ φ c gf₁ gf₂ h₁ h₂, pullbackCompHom_eq_hom c f₁ gf₁ h₁ M₁,
    pullbackCompHom_eq_hom c f₂ gf₂ h₂ M₂]
  exact Iso.hom_inv_id_assoc _ _

/-! ### The sheaf of matched families -/

section Matched

variable {I : Type u} {P : I → S.Modules} {B : I → I → S.Modules}
  (β : ∀ i j, P i ⟶ B i j) (γ : ∀ i j, P j ⟶ B i j)

/-- The diagram `P i ⟶ B i j ⟵ P j`. -/
def matchedIndex : Limits.MulticospanIndex (.prod I) S.Modules where
  left := P
  right := fun p ↦ B p.1 p.2
  fst := fun p ↦ β p.1 p.2
  snd := fun p ↦ γ p.1 p.2

/-- The sheaf of modules whose sections over `V` are the families of sections `s i` of the `P i`
over `V` such that `β i j` and `γ i j` send `s i` and `s j` to the same section of `B i j`. -/
def glueMatched : S.Modules := Limits.multiequalizer (matchedIndex β γ)

/-- The projection from the sheaf of matched families to `P i`. -/
def glueMatchedπ (i : I) : glueMatched β γ ⟶ P i := Limits.Multiequalizer.ι (matchedIndex β γ) i

/-- The projections of the sheaf of matched families are matched by `β` and `γ`. -/
theorem glueMatchedπ_comp (i j : I) :
    glueMatchedπ β γ i ≫ β i j = glueMatchedπ β γ j ≫ γ i j :=
  Limits.Multiequalizer.condition (matchedIndex β γ) (i, j)

/-- The functor of sections over an open `V`. -/
def matchedSectionsFunctor (V : S.Opens) : S.Modules ⥤ Ab.{u} :=
  Scheme.Modules.toPresheaf S ⋙ (CategoryTheory.evaluation _ _).obj (op V)

/-- Taking sections over an open preserves limits. -/
instance preservesLimitsMatchedSectionsFunctor (V : S.Opens) :
    Limits.PreservesLimitsOfSize.{u, u} (matchedSectionsFunctor (S := S) V) := by
  have h : Limits.PreservesLimitsOfSize.{u, u}
      ((CategoryTheory.evaluation ((Opens ↥S)ᵒᵖ) Ab.{u}).obj (op V)) := inferInstance
  unfold matchedSectionsFunctor
  exact Limits.comp_preservesLimits _ _

/-- The diagram of the sections over `V` of the diagram `P i ⟶ B i j ⟵ P j`. -/
def matchedSectionsIndex (V : S.Opens) : Limits.MulticospanIndex (.prod I) Ab.{u} where
  left i := Γ(P i, V)
  right p := Γ(B p.1 p.2, V)
  fst p := (β p.1 p.2).app V
  snd p := (γ p.1 p.2).app V

/-- The sections over `V` of the diagram `P i ⟶ B i j ⟵ P j` are `matchedSectionsIndex`. -/
def matchedComparison (V : S.Opens) :
    (matchedIndex β γ).multicospan ⋙ matchedSectionsFunctor V ≅
      (matchedSectionsIndex β γ V).multicospan :=
  Limits.WalkingMulticospan.functorExt (fun _ ↦ Iso.refl _) (fun _ ↦ Iso.refl _)

/-- The sections over `V` of the sheaf of matched families, as a multifork. -/
def matchedSectionsMultifork (V : S.Opens) :
    Limits.Multifork (matchedSectionsIndex β γ V) :=
  (Limits.Cone.postcompose (matchedComparison β γ V).hom).obj
    ((matchedSectionsFunctor V).mapCone (Limits.Multiequalizer.multifork (matchedIndex β γ)))

/-- The sections over `V` of the sheaf of matched families are a limit. -/
def matchedSectionsMultiforkIsLimit (V : S.Opens) :
    Limits.IsLimit (matchedSectionsMultifork β γ V) :=
  (Limits.IsLimit.postcomposeHomEquiv (matchedComparison β γ V) _).symm
    (Limits.isLimitOfPreserves (matchedSectionsFunctor V)
      (Limits.limit.isLimit (matchedIndex β γ).multicospan))

/-- The sections over `V` of the sheaf of matched families are the multiequalizer of the sections
of the `P i` and the `B i j`. -/
def matchedSectionsIso (V : S.Opens) :
    Γ(glueMatched β γ, V) ≅ Limits.multiequalizer (matchedSectionsIndex β γ V) :=
  Limits.IsLimit.conePointUniqueUpToIso (matchedSectionsMultiforkIsLimit β γ V)
    (Limits.limit.isLimit _)

/-- The isomorphism `matchedSectionsIso` is compatible with the projections. -/
theorem matchedSectionsIso_hom_comp (V : S.Opens) (i : I) :
    (matchedSectionsIso β γ V).hom ≫ Limits.Multiequalizer.ι (matchedSectionsIndex β γ V) i =
      (glueMatchedπ β γ i).app V :=
  (Limits.IsLimit.conePointUniqueUpToIso_hom_comp (matchedSectionsMultiforkIsLimit β γ V)
    (Limits.limit.isLimit (matchedSectionsIndex β γ V).multicospan)
    (Limits.WalkingMulticospan.left i)).trans (Category.comp_id _)

/-- A section of the sheaf of matched families is determined by its components. -/
theorem glueMatchedπ_app_injective (V : S.Opens) {x y : Γ(glueMatched β γ, V)}
    (h : ∀ i, (glueMatchedπ β γ i).app V x = (glueMatchedπ β γ i).app V y) : x = y := by
  refine (ConcreteCategory.bijective_of_isIso (matchedSectionsIso β γ V).hom).1 ?_
  refine Limits.Concrete.multiequalizer_ext _ _ fun i ↦ ?_
  have hi := matchedSectionsIso_hom_comp β γ V i
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, hi]
  exact h i

/-- Every matched family of sections over an open comes from a section of the sheaf of matched
families. -/
theorem exists_glueMatchedπ_app (V : S.Opens) (s : ∀ i, Γ(P i, V))
    (hs : ∀ i j, (β i j).app V (s i) = (γ i j).app V (s j)) :
    ∃ x : Γ(glueMatched β γ, V), ∀ i, (glueMatchedπ β γ i).app V x = s i := by
  obtain ⟨z, hz⟩ : ∃ z : ↥(Limits.multiequalizer (matchedSectionsIndex β γ V)),
      ∀ i, Limits.Multiequalizer.ι (matchedSectionsIndex β γ V) i z = s i := by
    refine ⟨(Limits.Concrete.multiequalizerEquiv (matchedSectionsIndex β γ V)).symm
      ⟨s, fun p ↦ hs p.1 p.2⟩, fun i ↦ ?_⟩
    rw [← Limits.Concrete.multiequalizerEquiv_apply, Equiv.apply_symm_apply]
  refine ⟨(matchedSectionsIso β γ V).inv z, fun i ↦ ?_⟩
  have h1 : (matchedSectionsIso β γ V).inv ≫ (glueMatchedπ β γ i).app V =
      Limits.Multiequalizer.ι (matchedSectionsIndex β γ V) i := by
    rw [← matchedSectionsIso_hom_comp β γ V i]
    exact Iso.inv_hom_id_assoc _ _
  rw [← ConcreteCategory.comp_apply, h1]
  exact hz i

end Matched

/-! ### Comparisons between the restrictions to two opens -/

section Opens

variable (Ua Ub W W' V : S.Opens)

/-- Restricting a module on `Ua` to `W ≤ Ua` and then to `W' ≤ W` is restricting it to `W'`. -/
theorem pushUnit_comp_opens (hW' : W' ≤ W) (haW : W ≤ Ua) (A : Ua.toScheme.Modules) :
    (pushUnit Ua.ι (S.homOfLE haW) W.ι (S.homOfLE_ι haW)).app A ≫
        ((pushUnit W.ι (S.homOfLE hW') W'.ι (S.homOfLE_ι hW')).app
            ((pullback (S.homOfLE haW)).obj A) ≫
          (pushforward W'.ι).map (pullbackCompHom (S.homOfLE hW') (S.homOfLE haW)
            (S.homOfLE (hW'.trans haW)) (S.homOfLE_homOfLE hW' haW) A)) =
      (pushUnit Ua.ι (S.homOfLE (hW'.trans haW)) W'.ι (S.homOfLE_ι (hW'.trans haW))).app A :=
  (pushUnit_comp Ua.ι (S.homOfLE haW) (S.homOfLE hW') W.ι W'.ι
    (S.homOfLE (hW'.trans haW)) (S.homOfLE_ι haW) (S.homOfLE_ι hW')
    (S.homOfLE_homOfLE hW' haW) A).symm

/-- The restriction of a module on `W` to `W' ≤ W` is an isomorphism on the sections over an open
`V` with `V ⊓ W ≤ W'`. -/
theorem isIso_pushUnit_homOfLE_app (hW' : W' ≤ W) (A : W.toScheme.Modules) (hV : V ⊓ W ≤ W') :
    IsIso (((pushUnit W.ι (S.homOfLE hW') W'.ι (S.homOfLE_ι hW')).app A).app V) := by
  refine isIso_pushUnit_app_app W.ι (S.homOfLE hW') W'.ι (S.homOfLE_ι hW') A V ?_
  rw [Scheme.opensRange_homOfLE]
  exact fun x hx ↦ hV ⟨hx, x.2⟩

/-- The restriction from `W` to `W' ≤ W` is compatible with a morphism `θ` over `W` and its
pullback `θ'` over `W'`. -/
theorem pushforward_map_comp_shrink (hW' : W' ≤ W) (haW : W ≤ Ua) (hbW : W ≤ Ub)
    (A : Ua.toScheme.Modules) (B : Ub.toScheme.Modules)
    (θ : (pullback (S.homOfLE haW)).obj A ⟶ (pullback (S.homOfLE hbW)).obj B)
    (θ' : (pullback (S.homOfLE (hW'.trans haW))).obj A ⟶
      (pullback (S.homOfLE (hW'.trans hbW))).obj B)
    (hθ : pullbackCompHom (S.homOfLE hW') (S.homOfLE haW) (S.homOfLE (hW'.trans haW))
          (S.homOfLE_homOfLE hW' haW) A ≫ θ' =
        (pullback (S.homOfLE hW')).map θ ≫ pullbackCompHom (S.homOfLE hW') (S.homOfLE hbW)
          (S.homOfLE (hW'.trans hbW)) (S.homOfLE_homOfLE hW' hbW) B) :
    (pushforward W.ι).map θ ≫
        ((pushUnit W.ι (S.homOfLE hW') W'.ι (S.homOfLE_ι hW')).app
            ((pullback (S.homOfLE hbW)).obj B) ≫
          (pushforward W'.ι).map (pullbackCompHom (S.homOfLE hW') (S.homOfLE hbW)
            (S.homOfLE (hW'.trans hbW)) (S.homOfLE_homOfLE hW' hbW) B)) =
      ((pushUnit W.ι (S.homOfLE hW') W'.ι (S.homOfLE_ι hW')).app
            ((pullback (S.homOfLE haW)).obj A) ≫
          (pushforward W'.ι).map (pullbackCompHom (S.homOfLE hW') (S.homOfLE haW)
            (S.homOfLE (hW'.trans haW)) (S.homOfLE_homOfLE hW' haW) A)) ≫
        (pushforward W'.ι).map θ' := by
  rw [← Category.assoc, NatTrans.naturality]
  simp only [Category.assoc, Functor.comp_map, ← Functor.map_comp, hθ]

/-- The restriction from `W` to `W' ≤ W` of a module on `Ub ≥ W` is an isomorphism on the
sections over an open `V` with `V ⊓ W ≤ W'`. -/
theorem isIso_shrink_app (hW' : W' ≤ W) (hbW : W ≤ Ub) (B : Ub.toScheme.Modules)
    (hV : V ⊓ W ≤ W') :
    IsIso (((pushUnit W.ι (S.homOfLE hW') W'.ι (S.homOfLE_ι hW')).app
          ((pullback (S.homOfLE hbW)).obj B) ≫
        (pushforward W'.ι).map (pullbackCompHom (S.homOfLE hW') (S.homOfLE hbW)
          (S.homOfLE (hW'.trans hbW)) (S.homOfLE_homOfLE hW' hbW) B)).app V) := by
  rw [Scheme.Modules.Hom.comp_app]
  have h₁ := isIso_pushUnit_homOfLE_app W W' V hW' ((pullback (S.homOfLE hbW)).obj B) hV
  have h₂ : IsIso (((pushforward W'.ι).map (pullbackCompHom (S.homOfLE hW') (S.homOfLE hbW)
      (S.homOfLE (hW'.trans hbW)) (S.homOfLE_homOfLE hW' hbW) B)).app V) := inferInstance
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h₁ h₂

/-- Restricting a module on `Ua` to `W'` and applying `θ'` is restricting it to `W`, applying `θ`
and restricting to `W'`, if `θ'` is the pullback of `θ`. -/
theorem pushUnit_comp_shrink (hW' : W' ≤ W) (haW : W ≤ Ua) (hbW : W ≤ Ub)
    (A : Ua.toScheme.Modules) (B : Ub.toScheme.Modules)
    (θ : (pullback (S.homOfLE haW)).obj A ⟶ (pullback (S.homOfLE hbW)).obj B)
    (θ' : (pullback (S.homOfLE (hW'.trans haW))).obj A ⟶
      (pullback (S.homOfLE (hW'.trans hbW))).obj B)
    (hθ : pullbackCompHom (S.homOfLE hW') (S.homOfLE haW) (S.homOfLE (hW'.trans haW))
          (S.homOfLE_homOfLE hW' haW) A ≫ θ' =
        (pullback (S.homOfLE hW')).map θ ≫ pullbackCompHom (S.homOfLE hW') (S.homOfLE hbW)
          (S.homOfLE (hW'.trans hbW)) (S.homOfLE_homOfLE hW' hbW) B) :
    (pushUnit Ua.ι (S.homOfLE (hW'.trans haW)) W'.ι (S.homOfLE_ι (hW'.trans haW))).app A ≫
        (pushforward W'.ι).map θ' =
      (pushUnit Ua.ι (S.homOfLE haW) W.ι (S.homOfLE_ι haW)).app A ≫
        (pushforward W.ι).map θ ≫
          ((pushUnit W.ι (S.homOfLE hW') W'.ι (S.homOfLE_ι hW')).app
              ((pullback (S.homOfLE hbW)).obj B) ≫
            (pushforward W'.ι).map (pullbackCompHom (S.homOfLE hW') (S.homOfLE hbW)
              (S.homOfLE (hW'.trans hbW)) (S.homOfLE_homOfLE hW' hbW) B)) := by
  rw [← pushUnit_comp_opens Ua W W' hW' haW A, Category.assoc,
    ← pushforward_map_comp_shrink Ua Ub W W' hW' haW hbW A B θ θ' hθ]

end Opens

/-! ### The unit of the adjunction as a comparison of pushforwards -/

/-- The unit along `g'` factors through the unit along `g`, for `h ≫ g = g'`. -/
theorem unit_eq_pushUnit_comp (g : Z ⟶ S) (h : Z' ⟶ Z) (g' : Z' ⟶ S) (hg : h ≫ g = g')
    (M : S.Modules) :
    (pullbackPushforwardAdjunction g').unit.app M =
      (pullbackPushforwardAdjunction g).unit.app M ≫
        (pushUnit g h g' hg).app ((pullback g).obj M) ≫
          (pushforward g').map (pullbackCompHom h g g' hg M) := by
  subst hg
  rw [pushUnit_app, pullbackCompHom, pullbackCongr_rfl_hom, pushforwardCongr_rfl_hom,
    unit_pullbackPushforwardAdjunction_comp]
  simp

/-- The adjoint of the pullback along `h` of a morphism `g^* M ⟶ K` is the adjoint of the
morphism followed by the comparison `g_* K ⟶ g'_* h^* K`. -/
theorem unit_comp_pushforward_map (g : Z ⟶ S) (h : Z' ⟶ Z) (g' : Z' ⟶ S) (hg : h ≫ g = g')
    {M : S.Modules} {K : Z.Modules} (ε : (pullback g).obj M ⟶ K)
    (ε' : (pullback g').obj M ⟶ (pullback h).obj K)
    (hε : pullbackCompHom h g g' hg M ≫ ε' = (pullback h).map ε) :
    (pullbackPushforwardAdjunction g').unit.app M ≫ (pushforward g').map ε' =
      ((pullbackPushforwardAdjunction g).unit.app M ≫ (pushforward g).map ε) ≫
        (pushUnit g h g' hg).app K := by
  rw [unit_eq_pushUnit_comp g h g' hg M, Category.assoc, Category.assoc, Category.assoc,
    ← Functor.map_comp, hε]
  exact congrArg (fun x ↦ (pullbackPushforwardAdjunction g).unit.app M ≫ x)
    (NatTrans.naturality (pushUnit g h g' hg) ε).symm

/-- The inverse of the composition isomorphism of the pullback pseudofunctor is the comparison
`c^* h^* A ⟶ k^* A`. -/
theorem mapComp'_inv_app_eq (c : Z'' ⟶ Z') (h : Z' ⟶ Z) (k : Z'' ⟶ Z) (hk : c ≫ h = k)
    (A : Z.Modules) :
    (modulePullbackPseudofunctor.mapComp' h.op.toLoc c.op.toLoc k.op.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hk])).inv.toNatTrans.app A =
      pullbackCompHom c h k hk A := by
  subst hk; rfl

/-- The transitions of the canonical descent datum of `M` are compatible with the comparisons to
the pullback of `M`. -/
theorem ofObj_hom_comp_mapComp'_inv_app {C : Type u₂} [Category.{v₂} C]
    {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat} {ι : Type w} {S₀ : C} {X : ι → C}
    {f : ∀ i, X i ⟶ S₀} (M : F.obj (.mk (op S₀))) {T : C} (q : T ⟶ S₀) {i₁ i₂ : ι}
    (f₁ : T ⟶ X i₁) (f₂ : T ⟶ X i₂) (h₁ : f₁ ≫ f i₁ = q) (h₂ : f₂ ≫ f i₂ = q) :
    (Pseudofunctor.DescentData.ofObj (f := f) M).hom q f₁ f₂ h₁ h₂ ≫
        (F.mapComp' (f i₂).op.toLoc f₂.op.toLoc q.op.toLoc
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, h₂])).inv.toNatTrans.app M =
      (F.mapComp' (f i₁).op.toLoc f₁.op.toLoc q.op.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, h₁])).inv.toNatTrans.app M :=
  (Iso.comp_inv_eq ((Cat.Hom.toNatIso (F.mapComp' (f i₂).op.toLoc f₂.op.toLoc q.op.toLoc
    (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, h₂]))).app M)).2 rfl

/-- The transitions of the canonical descent datum of a sheaf of modules `N` are compatible with
the comparisons to the pullback of `N`. -/
theorem ofObj_hom_comp_pullbackCompHom {I : Type v} {Y : I → Scheme.{u}} {f : ∀ i, Y i ⟶ S}
    (N : S.Modules) {T : Scheme.{u}} (q : T ⟶ S) {i₁ i₂ : I}
    (f₁ : T ⟶ Y i₁) (f₂ : T ⟶ Y i₂) (h₁ : f₁ ≫ f i₁ = q) (h₂ : f₂ ≫ f i₂ = q) :
    (Pseudofunctor.DescentData.ofObj (F := modulePullbackPseudofunctor) (f := f) N).hom
          q f₁ f₂ h₁ h₂ ≫ pullbackCompHom f₂ (f i₂) q h₂ N =
      pullbackCompHom f₁ (f i₁) q h₁ N := by
  rw [← mapComp'_inv_app_eq f₂ (f i₂) q h₂ N, ← mapComp'_inv_app_eq f₁ (f i₁) q h₁ N]
  exact ofObj_hom_comp_mapComp'_inv_app (F := modulePullbackPseudofunctor) N q f₁ f₂ h₁ h₂

section Retype

variable {I : Type v} {U : I → S.Opens}
  (D : modulePullbackPseudofunctor.DescentData (fun i ↦ (U i).ι))

/-- The sheaf of modules on `U a` of a descent datum. -/
def descentObj (a : I) : (U a).toScheme.Modules := D.obj a

/-- The transition of a descent datum over a scheme mapping to `U a` and `U b`. -/
def descentHom {T : Scheme.{u}} (q : T ⟶ S) {a b : I} (f₁ : T ⟶ (U a).toScheme)
    (f₂ : T ⟶ (U b).toScheme) (h₁ : f₁ ≫ (U a).ι = q) (h₂ : f₂ ≫ (U b).ι = q) :
    (pullback f₁).obj (descentObj D a) ⟶ (pullback f₂).obj (descentObj D b) :=
  D.hom q f₁ f₂ h₁ h₂

/-- The comparisons `c^* f^* ⟶ (c ≫ f)^*` intertwine a transition of a descent datum with its
pullback along `c`. -/
theorem pullbackCompHom_comp_descentHom {T T' : Scheme.{u}} (q : T ⟶ S) (q' : T' ⟶ S)
    (c : T' ⟶ T) (hq : c ≫ q = q') {a b : I} (f₁ : T ⟶ (U a).toScheme)
    (f₂ : T ⟶ (U b).toScheme) (g₁ : T' ⟶ (U a).toScheme) (g₂ : T' ⟶ (U b).toScheme)
    (hf₁ : f₁ ≫ (U a).ι = q) (hf₂ : f₂ ≫ (U b).ι = q)
    (hg₁ : c ≫ f₁ = g₁) (hg₂ : c ≫ f₂ = g₂)
    (hgq₁ : g₁ ≫ (U a).ι = q') (hgq₂ : g₂ ≫ (U b).ι = q') :
    pullbackCompHom c f₁ g₁ hg₁ (descentObj D a) ≫ descentHom D q' g₁ g₂ hgq₁ hgq₂ =
      (pullback c).map (descentHom D q f₁ f₂ hf₁ hf₂) ≫
        pullbackCompHom c f₂ g₂ hg₂ (descentObj D b) :=
  pullbackCompHom_comp_pullHom f₁ f₂ (D.hom q f₁ f₂ hf₁ hf₂) c g₁ g₂ hg₁ hg₂ _
    (D.pullHom_hom c q q' hq f₁ f₂ hf₁ hf₂ g₁ g₂ hg₁ hg₂)

/-- The cocycle condition for the transitions of a descent datum. -/
theorem descentHom_comp {T : Scheme.{u}} (q : T ⟶ S) {a b c : I} (f₁ : T ⟶ (U a).toScheme)
    (f₂ : T ⟶ (U b).toScheme) (f₃ : T ⟶ (U c).toScheme) (h₁ : f₁ ≫ (U a).ι = q)
    (h₂ : f₂ ≫ (U b).ι = q) (h₃ : f₃ ≫ (U c).ι = q) :
    descentHom D q f₁ f₂ h₁ h₂ ≫ descentHom D q f₂ f₃ h₂ h₃ = descentHom D q f₁ f₃ h₁ h₃ :=
  D.hom_comp q f₁ f₂ f₃ h₁ h₂ h₃

/-- The transition of a descent datum at one morphism is the identity. -/
theorem descentHom_self {T : Scheme.{u}} (q : T ⟶ S) {a : I} (f₁ : T ⟶ (U a).toScheme)
    (h₁ : f₁ ≫ (U a).ι = q) : descentHom D q f₁ f₁ h₁ h₁ = 𝟙 _ :=
  D.hom_self q f₁ h₁

end Retype

/-- A morphism `M ⟶ g_* K` along an open immersion `g` whose restriction to the source of `g` is
an isomorphism is the adjoint of an isomorphism `g^* M ≅ K`. -/
theorem exists_pullbackIso {X : Scheme.{u}} (g : X ⟶ S) [IsOpenImmersion g] {M : S.Modules}
    {K : X.Modules} (φ : M ⟶ (pushforward g).obj K)
    (hφ : IsIso ((restrictFunctor g).map φ)) :
    ∃ ε : (pullback g).obj M ≅ K,
      (pullbackPushforwardAdjunction g).unit.app M ≫ (pushforward g).map ε.hom = φ := by
  have hδ : IsIso ((restrictAdjunction g).counit.app K) := inferInstance
  refine ⟨((restrictFunctorIsoPullback g).app M).symm ≪≫ asIso ((restrictFunctor g).map φ) ≪≫
    asIso ((restrictAdjunction g).counit.app K), ?_⟩
  have hu : (pullbackPushforwardAdjunction g).unit.app M =
      (restrictAdjunction g).unit.app M ≫
        (pushforward g).map ((restrictFunctorIsoPullback g).hom.app M) :=
    (Adjunction.unit_leftAdjointUniq_hom_app (restrictAdjunction g)
      (pullbackPushforwardAdjunction g) M).symm
  rw [hu]
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, Iso.app_inv, Functor.map_comp,
    Category.assoc]
  rw [← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp, ← Functor.comp_map,
    ← NatTrans.naturality_assoc (restrictAdjunction g).unit φ]
  simp

/-- Morphisms `ε₁ : g₁^* N ⟶ K₁` and `ε₂ : g₂^* N ⟶ K₂` commute with a morphism
`θ : p₁^* K₁ ⟶ p₂^* K₂` over `T` and the canonical isomorphism `p₁^* g₁^* N ≅ p₂^* g₂^* N` if
their adjoints agree in the pushforward of `p₂^* K₂`. -/
theorem descentData_comm_of_unit {Z₁ Z₂ T : Scheme.{u}} {g₁ : Z₁ ⟶ S} {g₂ : Z₂ ⟶ S}
    {q : T ⟶ S} (p₁ : T ⟶ Z₁) (p₂ : T ⟶ Z₂) (hq₁ : p₁ ≫ g₁ = q) (hq₂ : p₂ ≫ g₂ = q)
    {N : S.Modules} {K₁ : Z₁.Modules} {K₂ : Z₂.Modules}
    (ε₁ : (pullback g₁).obj N ⟶ K₁) (ε₂ : (pullback g₂).obj N ⟶ K₂)
    (θ : (pullback p₁).obj K₁ ⟶ (pullback p₂).obj K₂)
    (ω : (pullback p₁).obj ((pullback g₁).obj N) ⟶ (pullback p₂).obj ((pullback g₂).obj N))
    (hω : ω ≫ pullbackCompHom p₂ g₂ q hq₂ N = pullbackCompHom p₁ g₁ q hq₁ N)
    (h : ((pullbackPushforwardAdjunction g₁).unit.app N ≫ (pushforward g₁).map ε₁) ≫
          (pushUnit g₁ p₁ q hq₁).app K₁ ≫ (pushforward q).map θ =
        ((pullbackPushforwardAdjunction g₂).unit.app N ≫ (pushforward g₂).map ε₂) ≫
          (pushUnit g₂ p₂ q hq₂).app K₂) :
    (pullback p₁).map ε₁ ≫ θ = ω ≫ (pullback p₂).map ε₂ := by
  have h₁ := unit_comp_pushforward_map g₁ p₁ q hq₁ ε₁
    (inv (pullbackCompHom p₁ g₁ q hq₁ N) ≫ (pullback p₁).map ε₁) (IsIso.hom_inv_id_assoc _ _)
  have h₂ := unit_comp_pushforward_map g₂ p₂ q hq₂ ε₂
    (inv (pullbackCompHom p₂ g₂ q hq₂ N) ≫ (pullback p₂).map ε₂) (IsIso.hom_inv_id_assoc _ _)
  have key : (inv (pullbackCompHom p₁ g₁ q hq₁ N) ≫ (pullback p₁).map ε₁) ≫ θ =
      inv (pullbackCompHom p₂ g₂ q hq₂ N) ≫ (pullback p₂).map ε₂ := by
    refine ((pullbackPushforwardAdjunction q).homEquiv N ((pullback p₂).obj K₂)).injective ?_
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
      h₁, h₂]
    simp only [Category.assoc] at h ⊢
    exact h
  have hω' : ω = pullbackCompHom p₁ g₁ q hq₁ N ≫ inv (pullbackCompHom p₂ g₂ q hq₂ N) := by
    rw [← hω, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [hω', Category.assoc, ← key]
  simp only [Category.assoc]
  rw [IsIso.hom_inv_id_assoc]

/-! ### Sections of the sheaf of matched families -/

section Matched

variable {I : Type u} {P : I → S.Modules} {B : I → I → S.Modules}
  (β : ∀ i j, P i ⟶ B i j) (γ : ∀ i j, P j ⟶ B i j)

/-- The projection from the sheaf of matched families to `P i` is bijective on the sections over
an open `V` if every `γ i j` is an isomorphism over `V` and sections that match a section of
`P i` match each other. -/
theorem bijective_glueMatchedπ_app (V : S.Opens) (i : I)
    (hγ : ∀ j, IsIso ((γ i j).app V)) (hii : β i i = γ i i)
    (hmatch : ∀ (j k : I) (z : Γ(P i, V)) (x : Γ(P j, V)) (y : Γ(P k, V)),
      (γ i j).app V x = (β i j).app V z → (γ i k).app V y = (β i k).app V z →
        (β j k).app V x = (γ j k).app V y) :
    Function.Bijective ((glueMatchedπ β γ i).app V) := by
  constructor
  · intro a b hab
    refine glueMatchedπ_app_injective β γ V fun j ↦ ?_
    have hj := hγ j
    refine (ConcreteCategory.bijective_of_isIso ((γ i j).app V)).1 ?_
    have h := ConcreteCategory.congr_hom (congrArg (fun α ↦ Scheme.Modules.Hom.app α V)
      (glueMatchedπ_comp β γ i j))
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h
    rw [← h a, ← h b, hab]
  · intro t
    choose s hs using fun j ↦
      have := hγ j
      (ConcreteCategory.bijective_of_isIso ((γ i j).app V)).2 ((β i j).app V t)
    have hsi : s i = t := by
      have hi := hγ i
      refine (ConcreteCategory.bijective_of_isIso ((γ i i).app V)).1 ?_
      rw [hs i, hii]
    obtain ⟨a, ha⟩ := exists_glueMatchedπ_app β γ V s
      (fun j k ↦ hmatch j k t (s j) (s k) (hs j) (hs k))
    exact ⟨a, (ha i).trans hsi⟩

end Matched

/-! ### Chosen pullbacks of inclusions of opens -/

/-- The intersection of two opens, as the fibre product of their inclusions. -/
def chosenPullbackOpens (U₁ U₂ : S.Opens) : Limits.ChosenPullback U₁.ι U₂.ι where
  pullback := (U₁ ⊓ U₂).toScheme
  p₁ := S.homOfLE inf_le_left
  p₂ := S.homOfLE inf_le_right
  condition := (isPullback_opens_inf U₁ U₂).w
  isLimit := (isPullback_opens_inf U₁ U₂).isLimit
  p := (U₁ ⊓ U₂).ι
  hp₁ := S.homOfLE_ι _

/-- The first projection is the inclusion of `U₁ ⊓ U₂` into `U₁`. -/
@[simp]
theorem chosenPullbackOpens_p₁ (U₁ U₂ : S.Opens) :
    (chosenPullbackOpens U₁ U₂).p₁ = S.homOfLE inf_le_left := rfl

/-- The second projection is the inclusion of `U₁ ⊓ U₂` into `U₂`. -/
@[simp]
theorem chosenPullbackOpens_p₂ (U₁ U₂ : S.Opens) :
    (chosenPullbackOpens U₁ U₂).p₂ = S.homOfLE inf_le_right := rfl

/-- The morphism to `S` is the inclusion of `U₁ ⊓ U₂`. -/
@[simp]
theorem chosenPullbackOpens_p (U₁ U₂ : S.Opens) :
    (chosenPullbackOpens U₁ U₂).p = (U₁ ⊓ U₂).ι := rfl

/-- The intersection of three opens, as a threefold fibre product of their inclusions. -/
def chosenPullback₃Opens (U₁ U₂ U₃ : S.Opens) :
    Limits.ChosenPullback₃ (chosenPullbackOpens U₁ U₂) (chosenPullbackOpens U₂ U₃)
      (chosenPullbackOpens U₁ U₃) where
  chosenPullback :=
    { pullback := ((U₁ ⊓ U₂) ⊓ (U₂ ⊓ U₃)).toScheme
      p₁ := S.homOfLE inf_le_left
      p₂ := S.homOfLE inf_le_right
      condition := (isPullback_opens_inf_le (inf_le_right : U₁ ⊓ U₂ ≤ U₂)
        (inf_le_left : U₂ ⊓ U₃ ≤ U₂)).w
      isLimit := (isPullback_opens_inf_le (inf_le_right : U₁ ⊓ U₂ ≤ U₂)
        (inf_le_left : U₂ ⊓ U₃ ≤ U₂)).isLimit
      p := S.homOfLE (inf_le_left.trans inf_le_right)
      hp₁ := by dsimp only [chosenPullbackOpens]; rw [Scheme.homOfLE_homOfLE] }
  p := ((U₁ ⊓ U₂) ⊓ (U₂ ⊓ U₃)).ι
  p₁ := S.homOfLE (inf_le_left.trans inf_le_left)
  p₃ := S.homOfLE (inf_le_right.trans inf_le_right)
  l :=
    { f := S.homOfLE (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right))
      f_p₁ := by dsimp only [chosenPullbackOpens]; rw [Scheme.homOfLE_homOfLE]
      f_p₂ := by dsimp only [chosenPullbackOpens]; rw [Scheme.homOfLE_homOfLE]
      f_p := by dsimp only [chosenPullbackOpens]; rw [Scheme.homOfLE_ι] }
  hp₁ := by dsimp only [chosenPullbackOpens]; rw [Scheme.homOfLE_homOfLE]
  hp₃ := by dsimp only [chosenPullbackOpens]; rw [Scheme.homOfLE_homOfLE]

/-! ### The gluing -/

section Glue

variable {I : Type u} {U : I → S.Opens}
  (D : modulePullbackPseudofunctor.DescentData (fun i ↦ (U i).ι))

/-- The restriction of the module of `D` on `U a` to an open `W ≤ U a`, pushed forward to `S`. -/
def glueRestrict (W : S.Opens) (a : I) (ha : W ≤ U a) : S.Modules :=
  (pushforward W.ι).obj ((pullback (S.homOfLE ha)).obj (descentObj D a))

/-- The comparison from the pushforward of the module of `D` on `U a` to its restriction to
`W ≤ U a`. -/
def glueRestrictUnit (W : S.Opens) (a : I) (ha : W ≤ U a) :
    (pushforward (U a).ι).obj (descentObj D a) ⟶ glueRestrict D W a ha :=
  (pushUnit (U a).ι (S.homOfLE ha) W.ι (S.homOfLE_ι ha)).app (descentObj D a)

/-- The transition of `D` over an open contained in `U a` and `U b`, pushed forward to `S`. -/
def glueTransition (W : S.Opens) (a b : I) (ha : W ≤ U a) (hb : W ≤ U b) :
    glueRestrict D W a ha ⟶ glueRestrict D W b hb :=
  (pushforward W.ι).map
    (descentHom D W.ι (S.homOfLE ha) (S.homOfLE hb) (S.homOfLE_ι ha) (S.homOfLE_ι hb))

/-- The cocycle condition for the transitions over an open `W`. -/
@[reassoc]
theorem glueTransition_comp (W : S.Opens) (a b c : I) (ha : W ≤ U a) (hb : W ≤ U b)
    (hc : W ≤ U c) :
    glueTransition D W a b ha hb ≫ glueTransition D W b c hb hc =
      glueTransition D W a c ha hc :=
  ((pushforward W.ι).map_comp _ _).symm.trans
    (congrArg (pushforward W.ι).map (descentHom_comp D W.ι _ _ _ _ _ _))

/-- The transition from `a` to itself is the identity. -/
theorem glueTransition_self (W : S.Opens) (a : I) (ha : W ≤ U a) (ha' : W ≤ U a) :
    glueTransition D W a a ha ha' = 𝟙 _ :=
  (congrArg (pushforward W.ι).map (descentHom_self D W.ι (S.homOfLE ha) (S.homOfLE_ι ha))).trans
    ((pushforward W.ι).map_id _)

/-- The restriction of the module of `D` on `U j` to the overlap `U i ⊓ U j`, pushed forward to
`S`. -/
def glueOverlap (i j : I) : S.Modules := glueRestrict D (U i ⊓ U j) j inf_le_right

/-- The restriction of the module on `U i` to the overlap `U i ⊓ U j`, followed by the transition
of `D`. -/
def glueFst (i j : I) : (pushforward (U i).ι).obj (descentObj D i) ⟶ glueOverlap D i j :=
  glueRestrictUnit D (U i ⊓ U j) i inf_le_left ≫
    glueTransition D (U i ⊓ U j) i j inf_le_left inf_le_right

/-- The restriction of the module on `U j` to the overlap `U i ⊓ U j`. -/
def glueSnd (i j : I) : (pushforward (U j).ι).obj (descentObj D j) ⟶ glueOverlap D i j :=
  glueRestrictUnit D (U i ⊓ U j) j inf_le_right

/-- The sheaf of modules on `S` glued from a descent datum for a family of opens: its sections
over `V` are the families of sections of the modules on the `U j` over the `U j ⊓ V` that agree
on the overlaps after the transitions of `D`. -/
def glueModule : S.Modules :=
  glueMatched (P := fun j ↦ (pushforward (U j).ι).obj (descentObj D j)) (B := glueOverlap D)
    (glueFst D) (glueSnd D)

/-- The two maps to the overlap of `U i` with itself agree. -/
theorem glueFst_self (i : I) : glueFst D i i = glueSnd D i i :=
  (congrArg (fun φ ↦ glueRestrictUnit D (U i ⊓ U i) i inf_le_left ≫ φ)
      (glueTransition_self D (U i ⊓ U i) i inf_le_left inf_le_right)).trans
    (Category.comp_id _)

/-- The restriction to the overlap `U i ⊓ U j` is an isomorphism on the sections over an open `V`
with `V ⊓ U j ≤ U i ⊓ U j`. -/
theorem isIso_glueSnd_app (i j : I) (V : S.Opens) (hV : V ⊓ U j ≤ U i ⊓ U j) :
    IsIso ((glueSnd D i j).app V) := by
  exact isIso_pushUnit_homOfLE_app (U j) (U i ⊓ U j) V inf_le_right (descentObj D j) hV

/-- For `W' ≤ W` contained in `U a` and `U b`, the restriction from `W` to `W'` is compatible
with the restrictions from `U a` and `U b` and with the transitions, and it is an isomorphism on
the sections over an open `V` with `V ⊓ W ≤ W'`. -/
theorem exists_glueShrink (a b : I) (W W' : S.Opens) (hWa : W ≤ U a) (hWb : W ≤ U b)
    (ha : W' ≤ U a) (hb : W' ≤ U b) (hW' : W' ≤ W) :
    ∃ σ : glueRestrict D W b hWb ⟶ glueRestrict D W' b hb,
      (∀ V : S.Opens, V ⊓ W ≤ W' → IsIso (σ.app V)) ∧
      glueRestrictUnit D W' b hb = glueRestrictUnit D W b hWb ≫ σ ∧
      glueRestrictUnit D W' a ha ≫ glueTransition D W' a b ha hb =
        glueRestrictUnit D W a hWa ≫ glueTransition D W a b hWa hWb ≫ σ :=
  ⟨_, fun V hV ↦ isIso_shrink_app (U b) W W' V hW' hWb (descentObj D b) hV,
    (pushUnit_comp_opens (U b) W W' hW' hWb (descentObj D b)).symm,
    pushUnit_comp_shrink (U a) (U b) W W' hW' hWa hWb (descentObj D a) (descentObj D b)
      (descentHom D W.ι (S.homOfLE hWa) (S.homOfLE hWb) (S.homOfLE_ι hWa) (S.homOfLE_ι hWb))
      (descentHom D W'.ι (S.homOfLE (hW'.trans hWa)) (S.homOfLE (hW'.trans hWb))
        (S.homOfLE_ι _) (S.homOfLE_ι _))
      (pullbackCompHom_comp_descentHom D W.ι W'.ι (S.homOfLE hW') (S.homOfLE_ι hW')
        (S.homOfLE hWa) (S.homOfLE hWb) (S.homOfLE (hW'.trans hWa))
        (S.homOfLE (hW'.trans hWb)) (S.homOfLE_ι hWa) (S.homOfLE_ι hWb)
        (S.homOfLE_homOfLE hW' hWa) (S.homOfLE_homOfLE hW' hWb) (S.homOfLE_ι _)
        (S.homOfLE_ι _))⟩

/-- Let `T` be an open contained in `U a` and `U b`.  Sections `x` of `D.obj a` and `y` of `D.obj b`
over `V` that match over `U a ⊓ U b` match over `T`, and the converse holds if `T` contains
`V ⊓ (U a ⊓ U b)`. -/
private theorem glueTransition_app_eq (a b : I) (T V : S.Opens) (ha : T ≤ U a) (hb : T ≤ U b)
    (x : Γ((pushforward (U a).ι).obj (descentObj D a), V))
    (y : Γ((pushforward (U b).ι).obj (descentObj D b), V)) :
    ((glueFst D a b).app V x = (glueSnd D a b).app V y →
      (glueTransition D T a b ha hb).app V ((glueRestrictUnit D T a ha).app V x) =
        (glueRestrictUnit D T b hb).app V y) ∧
    (V ⊓ (U a ⊓ U b) ≤ T →
      (glueTransition D T a b ha hb).app V ((glueRestrictUnit D T a ha).app V x) =
        (glueRestrictUnit D T b hb).app V y →
      (glueFst D a b).app V x = (glueSnd D a b).app V y) := by
  obtain ⟨σ, hiso, hsnd, hfst⟩ := exists_glueShrink D a b (U a ⊓ U b) T
    inf_le_left inf_le_right ha hb (le_inf ha hb)
  have h₁ : σ.app V ((glueFst D a b).app V x) =
      (glueTransition D T a b ha hb).app V ((glueRestrictUnit D T a ha).app V x) :=
    ConcreteCategory.congr_hom (congrArg (fun α ↦ Scheme.Modules.Hom.app α V)
      ((Category.assoc _ _ _).trans hfst.symm)) x
  have h₂ : σ.app V ((glueSnd D a b).app V y) = (glueRestrictUnit D T b hb).app V y :=
    ConcreteCategory.congr_hom (congrArg (fun α ↦ Scheme.Modules.Hom.app α V) hsnd.symm) y
  refine ⟨fun h ↦ by rw [← h₁, ← h₂, h], fun hV h ↦ ?_⟩
  have := hiso V hV
  exact (ConcreteCategory.bijective_of_isIso (σ.app V)).1 (by rw [h₁, h₂, h])

/-- Over an open `V ≤ U i`, sections of `D.obj j` and `D.obj k` that match a section of `D.obj i`
match each other. -/
theorem glueFst_app_eq_glueSnd_app (i j k : I) (V : S.Opens) (hVi : V ≤ U i)
    (z : Γ((pushforward (U i).ι).obj (descentObj D i), V))
    (x : Γ((pushforward (U j).ι).obj (descentObj D j), V))
    (y : Γ((pushforward (U k).ι).obj (descentObj D k), V))
    (hx : (glueSnd D i j).app V x = (glueFst D i j).app V z)
    (hy : (glueSnd D i k).app V y = (glueFst D i k).app V z) :
    (glueFst D j k).app V x = (glueSnd D j k).app V y := by
  have hi : U i ⊓ (U j ⊓ U k) ≤ U i := inf_le_left
  have hj : U i ⊓ (U j ⊓ U k) ≤ U j := inf_le_right.trans inf_le_left
  have hk : U i ⊓ (U j ⊓ U k) ≤ U k := inf_le_right.trans inf_le_right
  refine (glueTransition_app_eq D j k _ V hj hk x y).2 (inf_le_inf_right _ hVi) ?_
  rw [← (glueTransition_app_eq D i j _ V hi hj z x).1 hx.symm,
    ← (glueTransition_app_eq D i k _ V hi hk z y).1 hy.symm]
  exact ConcreteCategory.congr_hom (congrArg (fun α ↦ Scheme.Modules.Hom.app α V)
    (glueTransition_comp D _ i j k hi hj hk)) _

/-- The projection of the glued module to the module on `U i` is bijective on the sections over
an open contained in `U i`. -/
theorem bijective_glueMatchedπ_app_glue (i : I) (V : S.Opens) (hVi : V ≤ U i) :
    Function.Bijective ((glueMatchedπ (glueFst D) (glueSnd D) i).app V) :=
  bijective_glueMatchedπ_app (glueFst D) (glueSnd D) V i
    (fun j ↦ isIso_glueSnd_app D i j V (le_inf (inf_le_left.trans hVi) inf_le_right))
    (glueFst_self D i)
    (fun j k z a b ha hb ↦ glueFst_app_eq_glueSnd_app D i j k V hVi z a b ha hb)

/-- The projection of the glued module to the module on `U i` is an isomorphism over `U i`. -/
theorem isIso_restrictFunctor_map_glueMatchedπ (i : I) :
    IsIso ((restrictFunctor (U i).ι).map (glueMatchedπ (glueFst D) (glueSnd D) i)) := by
  rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
  intro W₀
  exact (ConcreteCategory.isIso_iff_bijective _).2
    (bijective_glueMatchedπ_app_glue D i ((U i).ι ''ᵁ W₀) ((U i).ι_image_le W₀))

end Glue

/-! ### Essential surjectivity -/

/-- For a family of open subschemes, every descent datum for sheaves of modules comes from a
sheaf of modules on the scheme. -/
theorem essSurj_toDescentData_opens {S : Scheme.{u}} {I : Type u} (U : I → S.Opens) :
    (modulePullbackPseudofunctor.toDescentData (fun i ↦ (U i).ι)).EssSurj where
  mem_essImage D := by
    choose e he using fun i ↦ exists_pullbackIso (U i).ι
      (glueMatchedπ (glueFst D) (glueSnd D) i) (isIso_restrictFunctor_map_glueMatchedπ D i)
    refine ⟨glueModule D, ⟨(Pseudofunctor.DescentData'.descentDataEquivalence
      modulePullbackPseudofunctor (fun a b ↦ chosenPullbackOpens (U a) (U b))
      (fun a b c ↦ chosenPullback₃Opens (U a) (U b) (U c))).fullyFaithfulInverse.preimageIso
        (Pseudofunctor.DescentData'.isoMk (fun i ↦ e i) ?_)⟩⟩
    intro i₁ i₂
    have hmatch := glueMatchedπ_comp (glueFst D) (glueSnd D) i₁ i₂
    rw [← he i₁, ← he i₂] at hmatch
    exact descentData_comm_of_unit (chosenPullbackOpens (U i₁) (U i₂)).p₁
      (chosenPullbackOpens (U i₁) (U i₂)).p₂ (chosenPullbackOpens (U i₁) (U i₂)).hp₁
      (chosenPullbackOpens (U i₁) (U i₂)).hp₂ (e i₁).hom (e i₂).hom _ _
      (ofObj_hom_comp_pullbackCompHom (glueModule D) _ _ _ _ _) hmatch

/-- For a family of open subschemes that cover the scheme, the descent functor on sheaves of modules
is an equivalence. -/
private theorem isEquivalence_toDescentData_opens {S : Scheme.{u}} {I : Type u} (U : I → S.Opens)
    (hU : ⨆ i, ((U i).ι).opensRange = ⊤) :
    (modulePullbackPseudofunctor.toDescentData (fun i ↦ (U i).ι)).IsEquivalence where
  faithful := (fullyFaithfulToDescentData hU).faithful
  full := (fullyFaithfulToDescentData hU).full
  essSurj := essSurj_toDescentData_opens U

/-- For a family of open immersions whose images cover the target, every descent datum for sheaves
of modules comes from a sheaf of modules. -/
theorem essSurj_toDescentData_zariski {S : Scheme.{u}} {I : Type v} {Y : I → Scheme.{u}}
    (f : ∀ i, Y i ⟶ S) [∀ i, IsOpenImmersion (f i)] (hf : ⨆ i, (f i).opensRange = ⊤) :
    (modulePullbackPseudofunctor.toDescentData f).EssSurj := by
  let W : Set.range (fun i ↦ (f i).opensRange) → S.Opens := Subtype.val
  have hW : ⨆ j, ((W j).ι).opensRange = ⊤ := by
    simp only [Scheme.Opens.opensRange_ι]
    exact iSup_range' (fun V : S.Opens ↦ V) _ |>.trans hf
  have := isEquivalence_toDescentData_opens W hW
  have h₁ : Sieve.ofArrows _ (fun j ↦ (W j).ι) ∈ Scheme.zariskiTopology.{u} S :=
    Precoverage.generate_mem_toGrothendieck ((Scheme.ofArrows_mem_precoverage_iff _).2
      ⟨fun x ↦ Opens.mem_iSup.1 (hW ▸ Opens.mem_top x), fun j ↦ inferInstance⟩)
  have h₂ : Sieve.ofArrows _ (fun j ↦ (W j).ι) ≤ Sieve.ofArrows Y f := by
    intro T g hg
    rw [Sieve.mem_ofArrows_iff] at hg ⊢
    obtain ⟨⟨_, i, rfl⟩, a, rfl⟩ := hg
    exact ⟨i, a ≫ (f i).isoOpensRange.inv,
      by rw [Category.assoc, (f i).isoOpensRange_inv_comp]⟩
  have := Pseudofunctor.DescentData.isEquivalence_toDescentData_of_sieve_le
    modulePullbackPseudofunctor h₁ h₂ (f := f)
  infer_instance

/-- Every quasi-coherent descent datum for a family of open immersions whose images cover the
target is effective. -/
@[stacks 023E "effectivity"]
theorem isEffective_zariski {S : Scheme.{u}} {I : Type v} {Y : I → Scheme.{u}}
    (f : ∀ i, Y i ⟶ S) [∀ i, IsOpenImmersion (f i)] (hf : ⨆ i, (f i).opensRange = ⊤)
    (D : QuasicoherentDescentData f) : D.IsEffective :=
  have := essSurj_toDescentData_zariski f hf
  isEffective_of_essSurj_zariski f hf D

/-- Every quasi-coherent descent datum for an open covering of a scheme is effective. -/
theorem isEffective_openCover {S : Scheme.{u}} (𝒰 : Scheme.OpenCover.{v} S)
    (D : QuasicoherentDescentData 𝒰.f) : D.IsEffective :=
  isEffective_zariski 𝒰.f 𝒰.iSup_opensRange D

end DCAG.Descent

end

end
