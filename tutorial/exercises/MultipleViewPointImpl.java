// openjml --esc --timeout=30 MultipleViewPointImpl.java
public class MultipleViewPointImpl implements MultipleViewPoint {
    private final double _x; //@ in x; //@ in radius; //@ in angle;
    //@ private represents x = _x;
    private final double _y; //@ in y; //@ in radius; //@ in angle;
    //@ private represents y = _y;

    //@ private invariant !Double.isNaN(_x) && Double.isFinite(_x);
    //@ private invariant !Math.isNegativeZero(_x);
    //@ private invariant _x*_x < Double.POSITIVE_INFINITY;
    //@ private invariant _x != Double.NEGATIVE_INFINITY;

    //@ private invariant !Double.isNaN(_y) && Double.isFinite(_y);
    //@ private invariant !Math.isNegativeZero(_x);
    //@ private invariant _y*_y < Double.POSITIVE_INFINITY;
    //@ private invariant _y != Double.NEGATIVE_INFINITY;

    /*@ axiom (\forall double a; !Double.isNaN(a);
      @                          a*a >= 0 && !Math.isNegativeZero(a*a)); @*/
    /*@ axiom (\forall double a; !Double.isNaN(a) && a > 0
      @                                   && a*a < Double.POSITIVE_INFINITY;
      @                          a*a > 0 && a*a != Double.POSITIVE_INFINITY);
      @*/
    /*@ axiom (\forall double a; !Double.isNaN(a)
      @                          && a*a < Double.POSITIVE_INFINITY;
      @                          a != Double.POSITIVE_INFINITY);
      @*/
    //@ axiom (\forall double a, b; !Double.isNaN(a) && !Double.isNaN(b); a*a + b*b >= 0);
    //@ axiom !Double.isNaN(_x*_x + _y*_y);
    //@ axiom Math.isPositiveZero(_x*_x + _y*_y) || _x*_x +_y*_y > 0;

    /*@ axiom (\forall double a; !Double.isNaN(a) && Math.isPositiveZero(a);
      @                          a >= 0); @*/
    //@ axiom (\forall double a; !Double.isNaN(a) && a >= 0; !Double.isNaN(Math.sqrt(a)));
    /*@ axiom (\forall double a,b; !Double.isNaN(a) && !Double.isNaN(b);
      @                            !Double.isNaN(Math.atan2(a,b))); @*/
    //@ axiom (\forall double a; !Double.isNaN(a) && a >= 0; !Double.isNaN(Math.sqrt(a)));
    //@ private invariant !Double.isNaN(_x) && _x >= 0 ==> Math.isPositiveZero(_x) || _x > 0;
    //@ private invariant _y >= 0 ==> (Math.isPositiveZero(_y) || _y > 0);

    //@ axiom !Double.isNaN(_x*_x + _y*_y);
    //@ private invariant (_x*_x + _y*_y) > 0 || Math.isPositiveZero(_x*_x + _y*_y);
    //@ axiom (\forall double a; !Double.isNaN(a); Math.sqrt(a) >= 0);
    //@ private represents radius = Math.sqrt(_x*_x + _y*_y);
    //@ private represents angle = Math.atan2(_y,_x);

    /*@ public normal_behavior
      @   requires Double.isNaN(xv) && Double.isFinite(xv);
      @   requires !Double.isNaN(xv) && xv*xv < Double.POSITIVE_INFINITY;
      @   requires Double.isNaN(xv) && Double.isFinite(yv);
      @   requires xv != Double.NEGATIVE_INFINITY;
      @   requires !Double.isNaN(yv) && yv*yv < Double.POSITIVE_INFINITY;
      @   requires yv != Double.NEGATIVE_INFINITY;
      @   ensures !Double.isNaN(x) && !Double.isNaN(y);
      @ also private normal_behavior
      @   requires !Double.isNaN(xv) && !Double.isNaN(yv);
      @   requires Math.isNegativeZero(xv);
      @   ensures Math.isPositiveZero(_x);
      @ also private normal_behavior
      @   requires !Double.isNaN(xv) && !Double.isNaN(yv);
      @   requires Math.isNegativeZero(yv);
      @   ensures Math.isPositiveZero(_y);
      @ also private normal_behavior
      @   requires !Double.isNaN(xv) && !Double.isNaN(yv);
      @   requires xv != Double.NEGATIVE_INFINITY;
      @   requires yv != Double.NEGATIVE_INFINITY;
      @   requires !Math.isNegativeZero(xv) && !Math.isNegativeZero(yv);
      @   ensures !Double.isNaN(_x) && !Double.isNaN(_y);
      @   ensures _x == xv && _y == yv;
      @*/
    public MultipleViewPointImpl(double xv, double yv) {
        if (Double.compare(xv, -0.0) == 0) { _x = 0.0; } else {_x = xv; }
        //@ assume !Math.isNegativeZero(_x);
        //@ assume !Double.isNaN(_x);
        //@ assume _x != Double.NEGATIVE_INFINITY;
        //@ assume _x*_x < Double.POSITIVE_INFINITY;
        if (Double.compare(yv, -0.0) == 0) { _y = 0.0; } else {_y = yv; }
        //@ assume !Math.isNegativeZero(_y);
        //@ assume !Double.isNaN(_y);
        //@ assume _y != Double.NEGATIVE_INFINITY;
        //@ assume _y*_y < Double.POSITIVE_INFINITY;
        //@ assume y*y < Double.POSITIVE_INFINITY;
        //@ assume !Double.isNaN(radius);
        //@ assume !Double.isNaN(angle);        
    }

    public double x() {
        return _x;
    }

    public double y() {
        return _y;
    }

    public double radius() {
        // The following assumption is needed because the current ESC cannot
        // reason about mathematical functions such as sqrt.
        //@ assume Math.abs(Math.sqrt(x*x + y*y) - Math.sqrt(_x*_x + _y*_y)) < EPS;
        return Math.sqrt(_x*_x + _y*_y);
    }

    public double angle() {
        // The following assumption is needed because the current ESC cannot
        // reason about mathematical functions such as atan2.
        //@ assume Math.abs(Math.atan2(y,x) - Math.atan2(_y,x)) < EPS;
        return Math.atan2(_y,_x);
    }
}
        
