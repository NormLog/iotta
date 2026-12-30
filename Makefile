DESTDIR ?= $(HOME)/bin
SBT ?= sbt
.PHONY: all native install clean test
all:
	$(SBT) 'prover/assembly'
	mkdir -p bin
	printf '%s\n' '#!/bin/sh' 'exec java -jar "$$0" "$$@"' > bin/iotta.tmp
	cat prover/target/iotta.jar >> bin/iotta.tmp
	chmod +x bin/iotta.tmp
	mv bin/iotta.tmp bin/iotta

native:
	$(SBT) 'prover/nativeImage'
	mkdir -p bin
	install -m 755 prover/target/native-image/iotta-prover bin/iotta-native.tmp
	mv bin/iotta-native.tmp bin/iotta-native

install: all
	mkdir -p "$(DESTDIR)"
	install -m 755 bin/iotta "$(DESTDIR)/iotta"

test: all
	$(SBT) test
	bin/iotta --help
	bin/iotta --version

clean:
	$(SBT) clean
	rm -rf bin
