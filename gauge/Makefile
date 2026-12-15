export PATH := $(HOME)/.elan/bin:$(PATH)

BUILD := build
LEAN_BIN ?= $(or $(shell command -v lean 2>/dev/null),$(HOME)/.elan/bin/lean)
LEANCHECKER ?= $(or $(shell command -v leanchecker 2>/dev/null),$(HOME)/.elan/bin/leanchecker)
FLOW_DIR := ../../FLOW
FLOW_LEAN_DIR := $(FLOW_DIR)/build/lean
FLOW_OLEAN := $(FLOW_LEAN_DIR)/Flow.olean
LEAN_BUILD := $(BUILD)/lean
PHYGAUGE_MODS := GaugeBundle ProjectiveBundle YangMillsBundle ConstructiveQFT LatticeBootstrap ColorGaugeBundle FermionBundle GravityBundle NullConeBundle UnifiedBundle QuantumDarwinismBundle VacuumFieldBundle NonlinearBindingBundle InfoBackreactionBundle OntologicalFrontierBundle
PHYGAUGE_OLEANS := $(patsubst %,$(LEAN_BUILD)/PhyGauge/%.olean,$(PHYGAUGE_MODS))
PHYGAUGE_CHECKS := $(patsubst %,$(LEAN_BUILD)/PhyGauge/%.checked,$(PHYGAUGE_MODS))
JOBS ?= 4

.PHONY: all lean fast-lean clean

all: lean

$(FLOW_OLEAN):
	$(MAKE) -C $(FLOW_DIR) lean

$(LEAN_BUILD)/PhyGauge/GaugeBundle.olean: lean/PhyGauge/GaugeBundle.lean $(FLOW_OLEAN)
	@mkdir -p $(LEAN_BUILD)/PhyGauge
	LEAN_PATH=$(LEAN_BUILD):$(FLOW_LEAN_DIR) $(LEAN_BIN) -DwarningAsError=true --root=lean -o $@ $<

$(LEAN_BUILD)/PhyGauge/ProjectiveBundle.olean: lean/PhyGauge/ProjectiveBundle.lean $(LEAN_BUILD)/PhyGauge/GaugeBundle.olean
	@mkdir -p $(LEAN_BUILD)/PhyGauge
	LEAN_PATH=$(LEAN_BUILD):$(FLOW_LEAN_DIR) $(LEAN_BIN) -DwarningAsError=true --root=lean -o $@ $<

$(LEAN_BUILD)/PhyGauge/YangMillsBundle.olean: lean/PhyGauge/YangMillsBundle.lean $(LEAN_BUILD)/PhyGauge/ProjectiveBundle.olean
	@mkdir -p $(LEAN_BUILD)/PhyGauge
	LEAN_PATH=$(LEAN_BUILD):$(FLOW_LEAN_DIR) $(LEAN_BIN) -DwarningAsError=true --root=lean -o $@ $<

$(LEAN_BUILD)/PhyGauge/ConstructiveQFT.olean: lean/PhyGauge/ConstructiveQFT.lean $(LEAN_BUILD)/PhyGauge/YangMillsBundle.olean
	@mkdir -p $(LEAN_BUILD)/PhyGauge
	LEAN_PATH=$(LEAN_BUILD):$(FLOW_LEAN_DIR) $(LEAN_BIN) -DwarningAsError=true --root=lean -o $@ $<

$(LEAN_BUILD)/PhyGauge/LatticeBootstrap.olean: lean/PhyGauge/LatticeBootstrap.lean $(LEAN_BUILD)/PhyGauge/ConstructiveQFT.olean
	@mkdir -p $(LEAN_BUILD)/PhyGauge
	LEAN_PATH=$(LEAN_BUILD):$(FLOW_LEAN_DIR) $(LEAN_BIN) -DwarningAsError=true --root=lean -o $@ $<

$(LEAN_BUILD)/PhyGauge/ColorGaugeBundle.olean: lean/PhyGauge/ColorGaugeBundle.lean $(LEAN_BUILD)/PhyGauge/YangMillsBundle.olean
	@mkdir -p $(LEAN_BUILD)/PhyGauge
	LEAN_PATH=$(LEAN_BUILD):$(FLOW_LEAN_DIR) $(LEAN_BIN) -DwarningAsError=true --root=lean -o $@ $<

$(LEAN_BUILD)/PhyGauge/FermionBundle.olean: lean/PhyGauge/FermionBundle.lean $(LEAN_BUILD)/PhyGauge/ColorGaugeBundle.olean
	@mkdir -p $(LEAN_BUILD)/PhyGauge
	LEAN_PATH=$(LEAN_BUILD):$(FLOW_LEAN_DIR) $(LEAN_BIN) -DwarningAsError=true --root=lean -o $@ $<

$(LEAN_BUILD)/PhyGauge/GravityBundle.olean: lean/PhyGauge/GravityBundle.lean $(LEAN_BUILD)/PhyGauge/FermionBundle.olean
	@mkdir -p $(LEAN_BUILD)/PhyGauge
	LEAN_PATH=$(LEAN_BUILD):$(FLOW_LEAN_DIR) $(LEAN_BIN) -DwarningAsError=true --root=lean -o $@ $<

$(LEAN_BUILD)/PhyGauge/NullConeBundle.olean: lean/PhyGauge/NullConeBundle.lean $(LEAN_BUILD)/PhyGauge/ConstructiveQFT.olean $(LEAN_BUILD)/PhyGauge/GravityBundle.olean
	@mkdir -p $(LEAN_BUILD)/PhyGauge
	LEAN_PATH=$(LEAN_BUILD):$(FLOW_LEAN_DIR) $(LEAN_BIN) -DwarningAsError=true --root=lean -o $@ $<

$(LEAN_BUILD)/PhyGauge/UnifiedBundle.olean: lean/PhyGauge/UnifiedBundle.lean $(LEAN_BUILD)/PhyGauge/GravityBundle.olean
	@mkdir -p $(LEAN_BUILD)/PhyGauge
	LEAN_PATH=$(LEAN_BUILD):$(FLOW_LEAN_DIR) $(LEAN_BIN) -DwarningAsError=true --root=lean -o $@ $<

$(LEAN_BUILD)/PhyGauge/QuantumDarwinismBundle.olean: lean/PhyGauge/QuantumDarwinismBundle.lean $(LEAN_BUILD)/PhyGauge/GravityBundle.olean
	@mkdir -p $(LEAN_BUILD)/PhyGauge
	LEAN_PATH=$(LEAN_BUILD):$(FLOW_LEAN_DIR) $(LEAN_BIN) -DwarningAsError=true --root=lean -o $@ $<

$(LEAN_BUILD)/PhyGauge/VacuumFieldBundle.olean: lean/PhyGauge/VacuumFieldBundle.lean $(LEAN_BUILD)/PhyGauge/NullConeBundle.olean $(LEAN_BUILD)/PhyGauge/QuantumDarwinismBundle.olean
	@mkdir -p $(LEAN_BUILD)/PhyGauge
	LEAN_PATH=$(LEAN_BUILD):$(FLOW_LEAN_DIR) $(LEAN_BIN) -DwarningAsError=true --root=lean -o $@ $<

$(LEAN_BUILD)/PhyGauge/NonlinearBindingBundle.olean: lean/PhyGauge/NonlinearBindingBundle.lean $(LEAN_BUILD)/PhyGauge/VacuumFieldBundle.olean
	@mkdir -p $(LEAN_BUILD)/PhyGauge
	LEAN_PATH=$(LEAN_BUILD):$(FLOW_LEAN_DIR) $(LEAN_BIN) -DwarningAsError=true --root=lean -o $@ $<

$(LEAN_BUILD)/PhyGauge/InfoBackreactionBundle.olean: lean/PhyGauge/InfoBackreactionBundle.lean $(LEAN_BUILD)/PhyGauge/NonlinearBindingBundle.olean $(LEAN_BUILD)/PhyGauge/GravityBundle.olean
	@mkdir -p $(LEAN_BUILD)/PhyGauge
	LEAN_PATH=$(LEAN_BUILD):$(FLOW_LEAN_DIR) $(LEAN_BIN) -DwarningAsError=true --root=lean -o $@ $<

$(LEAN_BUILD)/PhyGauge/OntologicalFrontierBundle.olean: lean/PhyGauge/OntologicalFrontierBundle.lean $(LEAN_BUILD)/PhyGauge/InfoBackreactionBundle.olean $(LEAN_BUILD)/PhyGauge/QuantumDarwinismBundle.olean $(LEAN_BUILD)/PhyGauge/NullConeBundle.olean
	@mkdir -p $(LEAN_BUILD)/PhyGauge
	LEAN_PATH=$(LEAN_BUILD):$(FLOW_LEAN_DIR) $(LEAN_BIN) -DwarningAsError=true --root=lean -o $@ $<

$(LEAN_BUILD)/PhyGauge.olean: lean/PhyGauge.lean $(PHYGAUGE_OLEANS)
	@mkdir -p $(LEAN_BUILD)
	LEAN_PATH=$(LEAN_BUILD):$(FLOW_LEAN_DIR) $(LEAN_BIN) -DwarningAsError=true --root=lean -o $@ $<

$(LEAN_BUILD)/PhyGauge/%.checked: $(LEAN_BUILD)/PhyGauge/%.olean
	LEAN_PATH=$(LEAN_BUILD):$(FLOW_LEAN_DIR) $(LEANCHECKER) PhyGauge.$* && touch $@

$(LEAN_BUILD)/PhyGauge.checked: $(LEAN_BUILD)/PhyGauge.olean $(PHYGAUGE_CHECKS)
	LEAN_PATH=$(LEAN_BUILD):$(FLOW_LEAN_DIR) $(LEANCHECKER) PhyGauge && touch $@

fast-lean: $(LEAN_BUILD)/PhyGauge.checked
	@echo "[PhyGauge] PASS (incremental): 16 modules built (-DwarningAsError=true) & leanchecker verified"

lean: $(LEAN_BUILD)/PhyGauge.olean
	@printf '%s\n' $(PHYGAUGE_MODS) | xargs -P $(JOBS) -I {} sh -c 'LEAN_PATH="$(LEAN_BUILD):$(FLOW_LEAN_DIR)" "$(LEANCHECKER)" PhyGauge."$$1" || exit 255' _ {}
	LEAN_PATH=$(LEAN_BUILD):$(FLOW_LEAN_DIR) $(LEANCHECKER) PhyGauge
	@echo "[PhyGauge] PASS: 16 modules built (-DwarningAsError=true) & leanchecker verified"

clean:
	rm -rf $(BUILD)
