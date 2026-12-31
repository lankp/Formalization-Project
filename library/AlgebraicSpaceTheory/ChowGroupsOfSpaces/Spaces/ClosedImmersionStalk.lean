/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedImmersionGeometricLength.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSupportInvariance
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleStalkPointDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleNeighborhoodBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRestrictionInverseImage

/-!
# Stalks of the direct image along a closed immersion

Let `f : X ⟶ Y` be a closed immersion of algebraic spaces, `G` a module on `X` and `x̄` a geometric
point of `X`.  The stalk of `f_*G` at `f(x̄)` is isomorphic to the stalk of `G` at `x̄`,
semilinearly over the map of étale local rings `𝒪_{Y, f(x̄)} ⟶ 𝒪_{X, x̄}`.

## Main definitions

* `AlgebraicGeometry.Space.chartDirectImage`: the direct image `f_*G`, whose sections over a scheme
  `V` étale over `Y` are the sections of `G` over `X ×_Y V`.
* `AlgebraicGeometry.Space.geometricStalkPushforwardMap`,
  `AlgebraicGeometry.Space.geometricStalkPushforwardAddEquiv`: the map of stalks, and the
  isomorphism.

## Main results

* `AlgebraicGeometry.Space.geometricStalkPushforwardMap_germ`: the map sends the germ of a section
  over `V` to its germ over `X ×_Y V`.
* `AlgebraicGeometry.Space.geometricStalkPushforwardMap_smul`: it is semilinear.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 05VQ, 0EE3
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u m v w t

attribute [local instance] FinallySmall.preservesColimitsOfShape_of_isFiltered

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS}

/-! ### The map of stalks -/

/-- The direct image `f_*G` of a module `G` along a closed immersion `f : X ⟶ Y` of algebraic
spaces: its sections over a scheme `V` étale over `Y` are the sections of `G` over `X ×_Y V`. -/
noncomputable abbrev chartDirectImage (f : X ⟶ Y) (hf : IsClosedImmersion B S hS f.hom)
    (G : Modules.{u, m} B S hS X.1 X.2) : Modules.{u, m} B S hS Y.1 Y.2 :=
  (smallBaseChangeModulePushforward B S hS f hf.rep).obj G

/-- The map from the stalk of `f_*G` at `f(x̄)` to the stalk of `G` at `x̄`, before the extension of
scalars to the étale local ring.  It sends the germ of a section over `V` to its germ over
`X ×_Y V`. -/
noncomputable def moduleStalkLargePushforwardMap (f : X ⟶ Y)
    (hf : IsClosedImmersion B S hS f.hom) (x : GeometricPoint B S hS X.1)
    (G : Modules.{u, m} B S hS X.1 X.2) :
    DCAG.moduleStalkLarge.{m} (etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2)
        (smallEtaleRingedTopos B S hS Y).O (chartDirectImage B S hS f hf G) →+
      DCAG.moduleStalkLarge.{m} (etaleSitePoint B S hS X.1 x X.2)
        (smallEtaleRingedTopos B S hS X).O G :=
  DCAG.moduleStalkLargeDescOfCompatibleFamily
    (etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2)
    (smallEtaleRingedTopos B S hS Y).O (chartDirectImage B S hS f hf G)
    (fun V q ↦ DCAG.moduleStalkLargeGerm (etaleSitePoint B S hS X.1 x X.2)
      (smallEtaleRingedTopos B S hS X).O G ((smallBaseChange B S hS f hf.rep).obj V)
      (smallBaseChangeFiberInv B S hS f hf.rep x V q))
    (by
      intro V W k q s
      refine Eq.trans (DCAG.moduleStalkLargeGerm_w (etaleSitePoint B S hS X.1 x X.2)
        (smallEtaleRingedTopos B S hS X).O G ((smallBaseChange B S hS f hf.rep).map k)
        (smallBaseChangeFiberInv B S hS f hf.rep x V q) s) ?_
      exact congrArg (fun z ↦ DCAG.moduleStalkLargeGerm (etaleSitePoint B S hS X.1 x X.2)
        (smallEtaleRingedTopos B S hS X).O G ((smallBaseChange B S hS f hf.rep).obj W) z s)
        (smallBaseChangeFiberInv_map B S hS f hf.rep x k q))

/-- The map of stalks before the extension of scalars, on germs. -/
theorem moduleStalkLargePushforwardMap_germ (f : X ⟶ Y)
    (hf : IsClosedImmersion B S hS f.hom) (x : GeometricPoint B S hS X.1)
    (G : Modules.{u, m} B S hS X.1 X.2) (V : SmallEtale B S hS Y.1)
    (q : GeometricFiber B S hS Y.1 (geometricPointMap f.hom x) V)
    (s : (chartDirectImage B S hS f hf G).val.obj (op V)) :
    moduleStalkLargePushforwardMap B S hS f hf x G
        (DCAG.moduleStalkLargeGerm
          (etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2)
          (smallEtaleRingedTopos B S hS Y).O (chartDirectImage B S hS f hf G) V q s) =
      DCAG.moduleStalkLargeGerm (etaleSitePoint B S hS X.1 x X.2)
        (smallEtaleRingedTopos B S hS X).O G ((smallBaseChange B S hS f hf.rep).obj V)
        (smallBaseChangeFiberInv B S hS f hf.rep x V q) s :=
  DCAG.moduleStalkLargeDescOfCompatibleFamily_germ
    (etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2)
    (smallEtaleRingedTopos B S hS Y).O (chartDirectImage B S hS f hf G) _ _ V q s

/-- The map from the stalk of `f_*G` at `f(x̄)` to the stalk of `G` at `x̄`, for a closed immersion
`f : X ⟶ Y` of algebraic spaces. -/
noncomputable def geometricStalkPushforwardMap (f : X ⟶ Y)
    (hf : IsClosedImmersion B S hS f.hom) (x : GeometricPoint B S hS X.1)
    (G : Modules.{u, m} B S hS X.1 X.2) :
    geometricModuleStalk B S hS Y (geometricPointMap f.hom x)
        (chartDirectImage B S hS f hf G) →+
      geometricModuleStalk B S hS X x G :=
  (geometricModuleStalkAddEquiv B S hS X x G).toAddMonoidHom.comp
    ((moduleStalkLargePushforwardMap B S hS f hf x G).comp
      (geometricModuleStalkAddEquiv B S hS Y (geometricPointMap f.hom x)
        (chartDirectImage B S hS f hf G)).symm.toAddMonoidHom)

/-- The map of stalks sends the germ at `f(x̄)` of a section of `f_*G` over an étale neighbourhood
`V` to its germ at `x̄` over `X ×_Y V`. -/
theorem geometricStalkPushforwardMap_germ (f : X ⟶ Y)
    (hf : IsClosedImmersion B S hS f.hom) (x : GeometricPoint B S hS X.1)
    (G : Modules.{u, m} B S hS X.1 X.2)
    (V : SmallEtaleNeighborhood (geometricPointMap f.hom x))
    (s : (chartDirectImage B S hS f hf G).val.obj (op V.chart)) :
    geometricStalkPushforwardMap B S hS f hf x G
        (geometricModuleStalkGerm B S hS Y (geometricPointMap f.hom x)
          (chartDirectImage B S hS f hf G) V s) =
      geometricModuleStalkGerm B S hS X x G
        ((SmallEtaleNeighborhood.baseChange B S hS f hf.rep x).obj V) s := by
  have h : (geometricModuleStalkAddEquiv B S hS Y (geometricPointMap f.hom x)
        (chartDirectImage B S hS f hf G)).symm
        (geometricModuleStalkGerm B S hS Y (geometricPointMap f.hom x)
          (chartDirectImage B S hS f hf G) V s) =
      DCAG.moduleStalkLargeGerm (etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2)
        (smallEtaleRingedTopos B S hS Y).O (chartDirectImage B S hS f hf G) V.chart
        ⟨V.point, V.point_comp⟩ s :=
    (AddEquiv.symm_apply_eq _).2 (geometricModuleStalkGerm_apply B S hS Y
      (geometricPointMap f.hom x)
      (chartDirectImage B S hS f hf G) V s)
  refine (congrArg (fun z ↦ geometricModuleStalkAddEquiv B S hS X x G
    (moduleStalkLargePushforwardMap B S hS f hf x G z)) h).trans ?_
  exact (congrArg (geometricModuleStalkAddEquiv B S hS X x G) (moduleStalkLargePushforwardMap_germ
    B S hS f hf x G V.chart ⟨V.point, V.point_comp⟩ s)).trans
    (geometricModuleStalkGerm_apply B S hS X x G
      ((SmallEtaleNeighborhood.baseChange B S hS f hf.rep x).obj V) s).symm

/-! ### Bijectivity -/

/-- The map of stalks is surjective. -/
theorem surjective_geometricStalkPushforwardMap (f : X ⟶ Y)
    (hf : IsClosedImmersion B S hS f.hom) (x : GeometricPoint B S hS X.1)
    (G : Modules.{u, m} B S hS X.1 X.2) :
    Function.Surjective (geometricStalkPushforwardMap B S hS f hf x G) := by
  intro z
  obtain ⟨U, t, hU⟩ := geometricModuleStalkGerm_jointly_surjective B S hS X x G z
  obtain ⟨V, ⟨mm⟩⟩ := SmallEtaleNeighborhood.exists_baseChange_hom B S hS f hf x U
  refine ⟨geometricModuleStalkGerm B S hS Y (geometricPointMap f.hom x)
    (chartDirectImage B S hS f hf G) V (G.val.map mm.hom.op t), ?_⟩
  refine Eq.trans (geometricStalkPushforwardMap_germ B S hS f hf x G V
    (G.val.map mm.hom.op t)) ?_
  exact (geometricModuleStalkGerm_map B S hS X x G mm t).trans hU

/-- The map of stalks is injective. -/
theorem injective_geometricStalkPushforwardMap (f : X ⟶ Y)
    (hf : IsClosedImmersion B S hS f.hom) (x : GeometricPoint B S hS X.1)
    (G : Modules.{u, m} B S hS X.1 X.2) :
    Function.Injective (geometricStalkPushforwardMap B S hS f hf x G) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro w hw
  obtain ⟨V, s, rfl⟩ := geometricModuleStalkGerm_jointly_surjective B S hS Y
    (geometricPointMap f.hom x) (chartDirectImage B S hS f hf G) w
  rw [geometricStalkPushforwardMap_germ] at hw
  obtain ⟨Wn, n, hn⟩ := (geometricModuleStalkGerm_eq_zero_iff B S hS X x G
    ((SmallEtaleNeighborhood.baseChange B S hS f hf.rep x).obj V) s).mp hw
  obtain ⟨V₀, ⟨k⟩⟩ := SmallEtaleNeighborhood.exists_baseChange_hom B S hS f hf x Wn
  obtain ⟨W₁, a, b, hab⟩ :=
    SmallEtaleNeighborhood.exists_baseChange_factorization B S hS f hf x V₀ V (k ≫ n)
  refine (geometricModuleStalkGerm_eq_zero_iff B S hS Y (geometricPointMap f.hom x)
    (chartDirectImage B S hS f hf G) V s).mpr ⟨W₁, b, ?_⟩
  have hb : (smallBaseChange B S hS f hf.rep).map b.hom =
      (smallBaseChange B S hS f hf.rep).map a.hom ≫ k.hom ≫ n.hom :=
    (congrArg SmallEtaleNeighborhood.Hom.hom hab).symm
  change G.val.presheaf.map ((smallBaseChange B S hS f hf.rep).map b.hom).op s = 0
  rw [hb]
  refine Eq.trans (ConcreteCategory.congr_hom (G.val.presheaf.map_comp
    (n.hom.op ≫ k.hom.op) ((smallBaseChange B S hS f hf.rep).map a.hom).op) s) ?_
  refine Eq.trans (congrArg
    (fun z ↦ G.val.presheaf.map ((smallBaseChange B S hS f hf.rep).map a.hom).op z)
    (Eq.trans (ConcreteCategory.congr_hom (G.val.presheaf.map_comp n.hom.op k.hom.op) s)
      (Eq.trans (congrArg (fun z ↦ G.val.presheaf.map k.hom.op z) hn)
        (map_zero (ConcreteCategory.hom (G.val.presheaf.map k.hom.op)))))) ?_
  exact map_zero (ConcreteCategory.hom
    (G.val.presheaf.map ((smallBaseChange B S hS f hf.rep).map a.hom).op))

/-! ### Semilinearity -/

/-- The germ at `x̄` of the pullback to `X ×_Y V` of a function on `V` is the image of its germ at
`f(x̄)` under the map of étale local rings. -/
theorem etaleLocalRingGerm_baseChange (f : X ⟶ Y) (hf : IsClosedImmersion B S hS f.hom)
    (x : GeometricPoint B S hS X.1)
    (V : SmallEtaleNeighborhood (geometricPointMap f.hom x))
    (rr : (structurePresheaf B S hS Y.1).obj (op V.chart)) :
    etaleLocalRingGerm B S hS X.1 x
        (op ((SmallEtaleNeighborhood.baseChange B S hS f hf.rep x).obj V))
        ((Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map
          (hf.rep.snd V.chart.1.hom)).op).hom rr) =
      etaleLocalRingMap X.2 f.hom x
        (etaleLocalRingGerm B S hS Y.1 (geometricPointMap f.hom x) (op V) rr) := by
  have hsnd : ((SmallEtaleNeighborhood.baseChange B S hS f hf.rep x).obj V).point ≫
      hf.rep.snd V.chart.1.hom = V.point :=
    congrArg Subtype.val (smallBaseChangeFiberMap_smallBaseChangeFiberInv B S hS f hf.rep x
      V.chart ⟨V.point, V.point_comp⟩)
  have hsq := etaleLocalRingMap_isEtaleLocalRingMap X.2 f.hom x
    ((SmallEtaleNeighborhood.baseChange B S hS f hf.rep x).obj V) V
    (hf.rep.snd V.chart.1.hom) (hf.rep.w V.chart.1.hom) hsnd
  exact congrArg (fun φ ↦ φ rr) hsq

/-- The map of stalks is semilinear on the germs of a function and a section over the same étale
neighbourhood. -/
theorem geometricStalkPushforwardMap_germ_smul (f : X ⟶ Y)
    (hf : IsClosedImmersion B S hS f.hom) (x : GeometricPoint B S hS X.1)
    (G : Modules.{u, m} B S hS X.1 X.2)
    (V : SmallEtaleNeighborhood (geometricPointMap f.hom x))
    (rr : ((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS Y.1 Y.2).O)).obj.obj (op V.chart))
    (s : (chartDirectImage B S hS f hf G).val.obj (op V.chart)) :
    geometricStalkPushforwardMap B S hS f hf x G
        (geometricModuleStalkGerm B S hS Y (geometricPointMap f.hom x)
          (chartDirectImage B S hS f hf G) V (rr • s)) =
      etaleLocalRingMap X.2 f.hom x
          (etaleLocalRingGerm B S hS Y.1 (geometricPointMap f.hom x) (op V) rr) •
        geometricStalkPushforwardMap B S hS f hf x G
          (geometricModuleStalkGerm B S hS Y (geometricPointMap f.hom x)
            (chartDirectImage B S hS f hf G) V s) := by
  rw [geometricStalkPushforwardMap_germ, geometricStalkPushforwardMap_germ]
  refine Eq.trans ?_ (congrArg (fun c ↦ c • geometricModuleStalkGerm B S hS X x G
      ((SmallEtaleNeighborhood.baseChange B S hS f hf.rep x).obj V) s)
    (etaleLocalRingGerm_baseChange B S hS f hf x V rr))
  exact geometricModuleStalkGerm_smul B S hS X x G
    ((SmallEtaleNeighborhood.baseChange B S hS f hf.rep x).obj V)
    ((Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map
      (hf.rep.snd V.chart.1.hom)).op).hom rr) s

/-- The map from the stalk of `f_*G` at `f(x̄)` to the stalk of `G` at `x̄` is semilinear over the
map of étale local rings. -/
theorem geometricStalkPushforwardMap_smul (f : X ⟶ Y)
    (hf : IsClosedImmersion B S hS f.hom) (x : GeometricPoint B S hS X.1)
    (G : Modules.{u, m} B S hS X.1 X.2)
    (r : etaleLocalRing B S hS Y.1 (geometricPointMap f.hom x))
    (z : geometricModuleStalk B S hS Y (geometricPointMap f.hom x)
      (chartDirectImage B S hS f hf G)) :
    geometricStalkPushforwardMap B S hS f hf x G (r • z) =
      etaleLocalRingMap X.2 f.hom x r •
        geometricStalkPushforwardMap B S hS f hf x G z := by
  have : IsCofiltered (SmallEtaleNeighborhood (geometricPointMap f.hom x)) :=
    isCofiltered_smallEtaleNeighborhood B S hS Y.1 Y.2 (geometricPointMap f.hom x)
  obtain ⟨N₁, a, hNa⟩ := (spaceGerms_isColimit Y.2).ι_jointly_surjective r
  obtain ⟨V₂, s, hs⟩ := geometricModuleStalkGerm_jointly_surjective B S hS Y
    (geometricPointMap f.hom x) (chartDirectImage B S hS f hf G) z
  obtain ⟨W, k₁, k₂, -⟩ := IsCofilteredOrEmpty.cone_objs N₁.unop V₂
  have hr : etaleLocalRingGerm B S hS Y.1 (geometricPointMap f.hom x) (op W)
      ((Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map
        ((SmallEtale.toOver B S hS Y.1).map k₁.hom)).op).hom a) = r :=
    (congrArg (fun φ ↦ φ a) (etaleLocalRingGerm_comp_map B S hS k₁)).trans hNa
  have hz : geometricModuleStalkGerm B S hS Y (geometricPointMap f.hom x)
      (chartDirectImage B S hS f hf G) W
      ((chartDirectImage B S hS f hf G).val.map k₂.hom.op s) = z :=
    (geometricModuleStalkGerm_map B S hS Y (geometricPointMap f.hom x)
      (chartDirectImage B S hS f hf G) k₂ s).trans hs
  obtain ⟨rr, hrr⟩ : ∃ rr : ((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS Y.1 Y.2).O)).obj.obj (op W.chart),
      etaleLocalRingGerm B S hS Y.1 (geometricPointMap f.hom x) (op W) rr = r := ⟨_, hr⟩
  obtain ⟨s', hs'⟩ : ∃ s' : (chartDirectImage B S hS f hf G).val.obj (op W.chart),
      geometricModuleStalkGerm B S hS Y (geometricPointMap f.hom x)
        (chartDirectImage B S hS f hf G) W s' = z := ⟨_, hz⟩
  rw [← hrr, ← hs']
  refine Eq.trans (congrArg (geometricStalkPushforwardMap B S hS f hf x G)
    (geometricModuleStalkGerm_smul B S hS Y (geometricPointMap f.hom x)
      (chartDirectImage B S hS f hf G) W rr s').symm) ?_
  exact geometricStalkPushforwardMap_germ_smul B S hS f hf x G W rr s'

/-- For a closed immersion `f : X ⟶ Y` of algebraic spaces, the stalk of `f_*G` at `f(x̄)` is
isomorphic, as an additive group, to the stalk of `G` at `x̄`. -/
noncomputable def geometricStalkPushforwardAddEquiv (f : X ⟶ Y)
    (hf : IsClosedImmersion B S hS f.hom) (x : GeometricPoint B S hS X.1)
    (G : Modules.{u, m} B S hS X.1 X.2) :
    geometricModuleStalk B S hS Y (geometricPointMap f.hom x)
        (chartDirectImage B S hS f hf G) ≃+
      geometricModuleStalk B S hS X x G :=
  AddEquiv.ofBijective (geometricStalkPushforwardMap B S hS f hf x G)
    ⟨injective_geometricStalkPushforwardMap B S hS f hf x G,
      surjective_geometricStalkPushforwardMap B S hS f hf x G⟩

end AlgebraicGeometry.Space

end
