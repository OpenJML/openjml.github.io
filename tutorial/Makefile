# Gnu Makefile for the OpenJML tutorial
# This is used to create the .out files from the JML sources (typically .jml)

RM=rm

T_CallerCallee2.out: T_CallerCallee.java
	openjml --esc T_CallerCallee.java 2>&1 | tee $@

%.out: %.java
	-`sed -n -e '1s!// !!p' $<` 2>&1 | tee $@



clean:
	$(RM) *.class *~
