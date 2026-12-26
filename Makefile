DESTDIR ?= $(HOME)/bin
SBT ?= sbt
.PHONY: all native install clean test
all:
	$(SBT) 'runtime/assembly'
	mkdir -p bin
	printf '%s\n' '#!/bin/sh' 'exec java -jar "$$0" "$$@"' > bin/iotta.tmp
	cat runtime/target/scala-3.9.0/iotta.jar >> bin/iotta.tmp
	chmod +x bin/iotta.tmp
	mv bin/iotta.tmp bin/iotta

native:
	$(SBT) 'runtime/nativeImage'
	mkdir -p bin
	install -m 755 runtime/target/native-image/iotta bin/iotta-native.tmp
	mv bin/iotta-native.tmp bin/iotta-native

install: all
	mkdir -p "$(DESTDIR)"
	install -m 755 bin/iotta "$(DESTDIR)/iotta"

test: all
	$(SBT) test
	python3 compare.py

clean:
	$(SBT) clean
	rm -rf bin
