export PATH := $(HOME)/.elan/bin:$(PATH)

FLOW_DIR ?= ../FLOW
FLOW_LEAN_DIR := $(FLOW_DIR)/build/lean
FLOW_OLEAN := $(FLOW_LEAN_DIR)/Flow.olean
BUILD := build
LEAN_BIN ?= $(or $(shell command -v lean 2>/dev/null),$(HOME)/.elan/bin/lean)
LEANCHECKER ?= $(or $(shell command -v leanchecker 2>/dev/null),$(HOME)/.elan/bin/leanchecker)
PYTHON ?= python3
AUDITOR ?= $(or $(wildcard ../Auditor/build/auditor),$(shell command -v auditor 2>/dev/null),$(HOME)/.local/bin/auditor)

.PHONY: all lean test verify clean

all: lean

$(FLOW_OLEAN):
	$(MAKE) -C $(FLOW_DIR) lean

$(BUILD)/lean/Phy/Noether.olean: Phy/Noether.lean $(FLOW_OLEAN)
	@mkdir -p $(BUILD)/lean/Phy
	LEAN_PATH=$(BUILD)/lean:$(FLOW_LEAN_DIR) $(LEAN_BIN) -DwarningAsError=true --root=. -o $@ $<

$(BUILD)/lean/Phy/HigherDimFrontier.olean: Phy/HigherDimFrontier.lean
	@mkdir -p $(BUILD)/lean/Phy
	$(LEAN_BIN) -DwarningAsError=true --root=. -o $@ $<

$(BUILD)/lean/Phy/ExactAme46.olean: Phy/ExactAme46.lean $(BUILD)/lean/Phy/HigherDimFrontier.olean
	@mkdir -p $(BUILD)/lean/Phy
	LEAN_PATH=$(BUILD)/lean $(LEAN_BIN) -DwarningAsError=true --root=. -o $@ $<

$(BUILD)/lean/Phy.olean: Phy.lean $(FLOW_OLEAN)
	@mkdir -p $(BUILD)/lean
	LEAN_PATH=$(BUILD)/lean:$(FLOW_LEAN_DIR) $(LEAN_BIN) -DwarningAsError=true --root=. -o $@ $<

lean: $(BUILD)/lean/Phy/Noether.olean $(BUILD)/lean/Phy/HigherDimFrontier.olean $(BUILD)/lean/Phy/ExactAme46.olean $(BUILD)/lean/Phy.olean
	LEAN_PATH=$(BUILD)/lean:$(FLOW_LEAN_DIR) $(LEANCHECKER) Phy.Noether
	LEAN_PATH=$(BUILD)/lean $(LEANCHECKER) Phy.HigherDimFrontier
	LEAN_PATH=$(BUILD)/lean $(LEANCHECKER) Phy.ExactAme46
	LEAN_PATH=$(BUILD)/lean:$(FLOW_LEAN_DIR) $(LEANCHECKER) Phy
	$(MAKE) -C gauge lean
	@echo "[PHY] PASS: all 16 Lean 4 modules compiled & leanchecker verified"

test:
	$(PYTHON) prototypes/phy_proto.py selftest

verify: lean test
	$(AUDITOR) scan -C . --bugs --strict
	@echo "=== PHY Track B: Lean 4 + Prototype + Auditor PASS ==="

clean:
	rm -rf $(BUILD)
	$(MAKE) -C gauge clean
